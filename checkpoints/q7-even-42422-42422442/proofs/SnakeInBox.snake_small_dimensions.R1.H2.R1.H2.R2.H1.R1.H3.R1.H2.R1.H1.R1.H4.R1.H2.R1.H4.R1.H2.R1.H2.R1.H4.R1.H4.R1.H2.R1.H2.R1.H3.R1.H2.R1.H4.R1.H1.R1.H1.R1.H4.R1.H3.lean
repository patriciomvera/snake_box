import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s22871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963882483530252364) (lf 57349) (lf 57349)) (node (lf 1613893) (lf 963857187447767070) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1071946881670430756) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 96216999387275) (lf 94567664304172) (lf 96216999387275) (lf 96216999387275)) (node (lf 5302231115) (lf 900815587817979950) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 1130534363923857512) (lf 139104127639725) (lf 139104127639725)) (lf 3416479)) (node (node (lf 3691307015) (lf 1144030863249358932) (lf 3691307015) (lf 3691307015)) (node (lf 8929188018558074372242) (lf 1008916274136809526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260727) (lf 891802890870751254) (lf 69826975260727) (lf 69826975260727)) (lf 89620667088924)) (node (node (lf 11363464594523139899412) (lf 7527172387765978988572) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810525) (lf 16844488712) (lf 1810525) (lf 1810525)) (lf 3326211) (lf 1008900880973791267))) (node (node (node (lf 1597579) (lf 1008922877850550356) (lf 1597579) (lf 1597579)) (node (lf 8412670172896167502018) (lf 1008893184392675358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 140748629434406) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 10182981059645083369476) (lf 1144009972528431150) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 130306155323589) (lf 954858784151830574) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 107756703088648) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 89620802043934)) (node (node (lf 3154485291) (lf 8264852999531353325596) (lf 3154485291) (lf 3154485291)) (node (lf 134155184283858) (lf 963882476215304256) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105591) (lf 1044925280483475492) (lf 2105591) (lf 2105591)) (lf 963856087936163868)) (node (node (lf 1548443) (lf 1144000075715428380) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 129752774836232) (lf 14832803997) (lf 14832803997)) (lf 3195157) (lf 13086867508))) (node (node (node (lf 4765048839) (lf 774704907478728732) (lf 4765048839) (lf 4765048839)) (node (lf 1035945575395639430) (lf 1008900880973856812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 140750642962500) (lf 16577798375) (lf 16577798375)) (lf 3539291)) (node (node (lf 990895282651873420) (lf 123154966773814) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100949364644900102929465414) (lf 8265105211006091182126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886993) (lf 107758045659144) (lf 17248886993) (lf 17248886993)) (lf 10939924544)) (node (node (lf 103915460010125) (lf 783712100693688348) (lf 103915460010125) (lf 103915460010125)) (node (lf 135254830145746) (lf 1144037459110920256) (lf 135254830145746) (lf 135254830145746)) (node (lf 114852565098911132447113276) (lf 8560181070686570725444) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 86865915330590)) (node (node (lf 4094074925) (lf 774706002561171486) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 891797947766325260) (lf 15101321431) (lf 15101321431)) (lf 3227941) (lf 112161125400640))) (node (node (node (lf 95118293049483) (lf 86871082713118) (lf 95118293049483) (lf 95118293049483)) (node (lf 48933166948361) (lf 918828887218683948) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 1044949473161969744) (lf 7449960523) (lf 7449960523)) (lf 3342701)) (node (node (lf 303139) (lf 1135017066924834888) (lf 303139) (lf 303139)) (node (lf 14027432081) (lf 1144024264971190324) (lf 14027432081) (lf 14027432081)) (node (lf 68727329415221) (lf 76967290503180) (lf 68727329415221) (lf 68727329415221)) (lf 123154966773827)) (node (node (lf 855780147877691534) (lf 1144000075715215388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608356753915930) (lf 1135030259721961550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 1044949469739286608) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1134996726899245086)) (node (node (lf 4228243487) (lf 900806791724957726) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 1130534357884059662) (lf 17248821471) (lf 17248821471)) (lf 3522875) (lf 139648916504640)))) (node (node (node (node (lf 548871) (lf 1144026463994478659) (lf 548871) (lf 548871)) (node (lf 97926681115943860034904130) (lf 7527172388865490616350) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 882796796832153638) (lf 1990891) (lf 1990891)) (lf 3457357)) (node (node (lf 783713206178758790) (lf 1135001673762045996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15772262603) (lf 1008901980485484590) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1071986464089030764) (lf 15906676909) (lf 15906676909)) (lf 3539325)) (node (node (lf 1035923583015338118) (lf 1135030261064368224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327403610181) (lf 1008923970718318646) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390102) (lf 1044943972181000214) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 89620667170844)) (node (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 91269867290632) (lf 6510321693) (lf 6510321693)) (lf 3547567) (lf 95661001654307))) (node (node (node (lf 2483101701) (lf 1144030866671910996) (lf 2483101701) (lf 2483101701)) (node (lf 8412670172895966150788) (lf 9371900839435329765406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 891820486613844036) (lf 16443547813) (lf 16443547813)) (lf 3539285)) (node (node (lf 10256777044238822162438) (lf 112159850332212) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8117504253868195217548) (lf 1144009971319963694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 5905760264) (lf 16040911023) (lf 16040911023)) (lf 94567664214060)) (node (node (lf 11745468587) (lf 774704901304713244) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 116553870327872) (lf 1761367) (lf 1761367)) (node (lf 2105577) (lf 1153049058962374692) (lf 2105577) (lf 2105577)) (lf 1008913529384468508)) (node (node (lf 1564827) (lf 9371900838335818137628) (lf 1564827) (lf 1564827)) (node (lf 9298167940976408625308) (lf 134150821412872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3375389) (lf 123151745187875))) (node (node (node (lf 1188989884648439812) (lf 85771571167260) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 57729259987013) (lf 900814488306450476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1130517868967493702) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 10551960982613777399822) (lf 112159850332224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929432590) (lf 9372080992216517935150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753462198480) (lf 108857557303304) (lf 140753462198480) (lf 140753462198480)) (lf 109960827043907)) (node (node (lf 1062952877763674276) (lf 783712102304301084) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53332287348821) (lf 9371900862525073948744) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345000124) (lf 1153035866970128452) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 918821190502735902)) (node (node (lf 8389107757) (lf 9297933719155262193694) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111)) (lf 3391797) (lf 5235040320))) (node (node (node (lf 112711552966797) (lf 86871082909726) (lf 112711552966797) (lf 112711552966797)) (node (lf 57729796874249) (lf 9298077842039919706156) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 140751448268880) (lf 15906726059) (lf 15906726059)) (lf 3342703)) (node (node (lf 1368227) (lf 963882480107700300) (lf 1368227) (lf 1368227)) (node (lf 15101206673) (lf 1008922871206674484) (lf 15101206673) (lf 15101206673)) (node (lf 13724936101522781798484) (lf 882782497342144524) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 138551552508028)) (node (node (lf 1071961176664227982) (lf 954848888547098652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2056413) (lf 9371954912317672259668) (lf 2056413) (lf 2056413)) (node (lf 2105599) (lf 140753058463832) (lf 2105599) (lf 2105599)) (lf 1144001175226966046)) (node (node (lf 17114325167) (lf 1008893184392462366) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 127553751547924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440961) (lf 109964249645128)))) (node (node (node (node (lf 1138821) (lf 123151745400899) (lf 1138821) (lf 1138821)) (node (lf 97926681115943859833552900) (lf 9298059819944828796958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130517866820010022) (lf 7047258181) (lf 7047258181)) (lf 3457359)) (node (node (lf 1543675923) (lf 95667175817262) (lf 1543675923) (lf 1543675923)) (node (lf 59928551710733) (lf 900815587817996334) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 140754334629998) (lf 139104127590605) (lf 139104127590605)) (lf 3441023)) (node (node (lf 319497) (lf 6420178592157042720796) (lf 319497) (lf 319497)) (node (lf 102762974726248130400632900) (lf 109956397858880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 747687704002871332) (lf 16577880279) (lf 16577880279)) (lf 918820090991370268)) (node (node (lf 499739) (lf 7822338307344378200092) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 108862053597192) (lf 8389369933) (lf 8389369933)) (lf 3326217) (lf 1008901980485607470))) (node (node (node (lf 4630683653) (lf 1144031961552699459) (lf 4630683653) (lf 4630683653)) (node (lf 98531217785703672605851654) (lf 9371954882630858309662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 107762542116932) (lf 7986815079) (lf 7986815079)) (lf 3211609)) (node (node (lf 1286299) (lf 123154966773812) (lf 1286299) (lf 1286299)) (node (lf 8707854109071898083468) (lf 8265042160611307880494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936173) (lf 90165859352584) (lf 17248936173) (lf 17248936173)) (lf 9664102435)) (node (node (lf 3020251149) (lf 7527046286976412385308) (lf 3020251149) (lf 3020251149)) (node (lf 65426915254295) (lf 139646433083456) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 8560181054193896308774) (lf 2072827) (lf 2072827)) (lf 1144003926019784732)) (node (node (lf 1400987) (lf 9371954881531346681884) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 17181138952) (lf 8523620447) (lf 8523620447)) (lf 3490077) (lf 10939269174))) (node (node (node (lf 2885804043) (lf 954848892573876252) (lf 2885804043) (lf 2885804043)) (node (lf 44535120453641) (lf 963864884029161516) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1130531063107223622) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 10671595665) (lf 123154966773824) (lf 10671595665) (lf 10671595665)) (node (lf 53331750412365) (lf 5235015732) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986896979) (lf 114355115524104) (lf 7986896979) (lf 7986896979)) (lf 10939924558)) (node (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 1549291054346977352) (lf 9372081006510169096264) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14093884496544902529118) (lf 1153049061109858372) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 107212987547678)) (node (node (lf 16980091037) (lf 783713200876404766) (lf 16980091037) (lf 16980091037)) (node (lf 53332690018385) (lf 747682759824424974) (lf 53332690018385) (lf 53332690018385)) (lf 3522869) (lf 116561319460928))) (node (node (node (lf 7527046286980775231620) (lf 1134993977180651550) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 128107132035271) (lf 1135001672419491884) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478797) (lf 138004279394392) (lf 68726792478797) (lf 68726792478797)) (lf 3211639)) (node (node (lf 88255274414894044026257412) (lf 116557896908878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7718215763) (lf 1144052852273938484) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576213) (lf 8560172032700990390284) (lf 139104664576213) (lf 139104664576213)) (lf 734173611149213724)) (node (node (lf 532525) (lf 900805692213428252) (lf 532525) (lf 532525)) (node (lf 2056415) (lf 9372081019704308629600) (lf 2056415) (lf 2056415)) (lf 17249050849) (lf 94562295316515)) (node (node (lf 565315) (lf 918821190502891550) (lf 565315) (lf 565315)) (node (lf 843843) (lf 138004279394326) (lf 843843) (lf 843843)) (lf 3195205) (lf 1135017065582231619)))) (node (node (node (node (lf 1204359) (lf 139651063988302) (lf 1204359) (lf 1204359)) (node (lf 125908377215173) (lf 9298077834343338311710) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549)) (lf 3162451)) (node (node (lf 46731190509587) (lf 954858788178526254) (lf 46731190509587) (lf 46731190509587)) (node (lf 59928551661581) (lf 1144009971319881774) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 747674506507681800) (lf 1957999) (lf 1957999)) (lf 13086654499)) (node (node (lf 860197) (lf 7379409283991684235292) (lf 860197) (lf 860197)) (node (lf 134704470319301) (lf 1135017065582231616) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 8560181053094384680996) (lf 140204310421719) (lf 140204310421719)) (lf 954852741669879836)) (node (node (lf 94905178124558540946620442) (lf 954848888547295260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 10402594824) (lf 15101305037) (lf 15101305037)) (lf 3293453) (lf 10939269172))) (node (node (node (lf 1543577607) (lf 1144052854756982908) (lf 1543577607) (lf 1543577607)) (node (lf 1035945575462789314) (lf 7527055302971760164908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 1062957274601717828) (lf 7449927751) (lf 7449927751)) (lf 3359067)) (node (node (lf 1286173) (lf 109960827043894) (lf 1286173) (lf 1286173)) (node (lf 61028331806735) (lf 963865983540903982) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936145) (lf 91265370996744) (lf 17248936145) (lf 17248936145)) (lf 10939924534)) (node (node (lf 3020201997) (lf 8264916049926136627228) (lf 3020201997) (lf 3020201997)) (node (lf 103366625961301253300994070) (lf 1144030862041055296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 1153049059096592422) (lf 2072701) (lf 2072701)) (lf 878296495940796446)) (node (node (lf 4362575925) (lf 774706000950558750) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130481581190922252) (lf 6376054815) (lf 6376054815)) (lf 3440927) (lf 123151745310774))) (node (node (node (lf 42333143932939) (lf 1144000076923781148) (lf 42333143932939) (lf 42333143932939)) (node (lf 48933703852101) (lf 7527172396562072010796) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908965) (lf 140750776918086) (lf 1908965) (lf 1908965)) (lf 3309929)) (node (node (lf 1843357) (lf 109960827093064) (lf 1843357) (lf 1843357)) (node (lf 123709085556937) (lf 138546787123252) (lf 123709085556937) (lf 123709085556937)) (node (lf 16309182643) (lf 135247849783304) (lf 16309182643) (lf 16309182643)) (lf 116561319952468)) (node (node (lf 7449468967) (lf 918820090991247388) (lf 7449468967) (lf 7449468967)) (node (lf 778323) (lf 9298167931624653324364) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 1044943972181147718) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 963877533244899358)) (node (node (lf 8523358271) (lf 8264925058224903012382) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 1044920335231418382) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506487) (lf 123151745310784))) (node (node (node (lf 43432789794827) (lf 94567664107564) (lf 43432789794827) (lf 43432789794827)) (node (lf 1044949476249747652) (lf 9298167914032467279916) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 17181925464) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075)) (node (node (lf 125355399856260) (lf 139647641436238) (lf 125355399856260) (lf 125355399856260)) (node (lf 16309199059) (lf 116553870213174) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 6125057700878335901710) (lf 139104664461525) (lf 139104664461525)) (lf 783715955829489692)) (node (node (lf 7717953587) (lf 963856087936139292) (lf 7717953587) (lf 7717953587)) (node (lf 1728667) (lf 137998104625160) (lf 1728667) (lf 1728667)) (lf 3187075) (lf 918841537910636588)) (node (node (lf 1614019) (lf 900806791725056030) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349)) (lf 3342661) (lf 112163272900684))))) (node (node (node (node (node (lf 90117) (lf 1008918473160097859) (lf 90117) (lf 90117)) (node (lf 46734412161093) (lf 1008893184392560670) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1107975678689460260) (lf 1990887) (lf 1990887)) (lf 3293515)) (node (node (lf 96216999387271) (lf 954857688666898476) (lf 96216999387271) (lf 96216999387271)) (node (lf 7181295691) (lf 918829986595897390) (lf 7181295691) (lf 7181295691)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029)) (lf 3441021)) (node (node (lf 95668720124038) (lf 1008923973939626070) (lf 95668720124038) (lf 95668720124038)) (node (lf 1744981) (lf 1008918473160097846) (lf 1744981) (lf 1744981)) (node (lf 69826975162455) (lf 90165859352598) (lf 69826975162455) (lf 69826975162455)) (lf 85766403702812)) (node (node (lf 11363716799950764785700) (lf 900805692616146972) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510321749) (lf 10402054152) (lf 6510321749) (lf 6510321749)) (lf 3416479) (lf 1008900880973979692))) (node (node (node (lf 7158066364012550996100) (lf 1135023662652096579) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7822338331541218279556) (lf 1134993975838097438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 140754334040102) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 30238650327059) (lf 9664118836) (lf 30238650327059) (lf 30238650327059)) (node (lf 114912724033677) (lf 963865983540789294) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 5905743880) (lf 17114718443) (lf 17114718443)) (lf 86871082819614)) (node (node (lf 3020251147) (lf 9297870667660967264284) (lf 3020251147) (lf 3020251147)) (node (lf 134154714497220) (lf 1008918473160097856) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023657) (lf 1062939679261392932) (lf 2023657) (lf 2023657)) (lf 963877533110681628)) (node (node (lf 2056381) (lf 7896161312436369653788) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 138004547862536) (lf 16980353229) (lf 16980353229)) (lf 3277077) (lf 116553870237748))) (node (node (node (lf 11208351879) (lf 783712106733486108) (lf 11208351879) (lf 11208351879)) (node (lf 1646665) (lf 1135001672419278892) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 140750642700356) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 1302559) (lf 138548129792054) (lf 1302559) (lf 1302559)) (node (lf 100948774286038799349235726) (lf 9298122879135705120814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153052362330144976) (lf 1044942872669356040) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 9664225344)) (node (node (lf 130303739076749) (lf 783712101364776988) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254360342726) (lf 1144052852273938496) (lf 135254360342726) (lf 135254360342726)) (node (lf 139104664527037) (lf 1153030369411907652) (lf 139104664527037) (lf 139104664527037)) (lf 89620801388574)) (node (node (lf 4094074909) (lf 7822194193255813709854) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 936833944040112140) (lf 17114603743) (lf 17114603743)) (lf 3244331) (lf 112155286855744))) (node (node (node (lf 95118293082253) (lf 86871082795038) (lf 95118293082253) (lf 95118293082253)) (node (lf 57729259970569) (lf 7822338316140471222316) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1130531063778312272) (lf 7449960491) (lf 7449960491)) (lf 3244399)) (node (node (lf 352291) (lf 1144024266179592264) (lf 352291) (lf 352291)) (node (lf 15101206729) (lf 1008918473160097844) (lf 15101206729) (lf 15101206729)) (node (lf 68727329300565) (lf 882782497342128140) (lf 68727329300565) (lf 68727329300565)) (lf 123158389719136)) (node (node (lf 1071961176664260774) (lf 85766202376220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827037) (lf 1144037459110920270) (lf 1827037) (lf 1827037)) (node (lf 17249067261) (lf 140751447720016) (lf 17249067261) (lf 17249067261)) (lf 1134993975838007326)) (node (node (lf 8523341871) (lf 918821190502875166) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 140754333843470) (lf 15101305041) (lf 15101305041)) (lf 3350935) (lf 139646432993344)))) (node (node (node (node (lf 548883) (lf 1144026468625399884) (lf 548883) (lf 548883)) (node (lf 97926090784102505085681668) (lf 900806792127774750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819)) (lf 3490125)) (node (node (lf 14026940559) (lf 1144008873016803372) (lf 14026940559) (lf 14026940559)) (node (lf 1053954476615417994) (lf 1135002771930906670) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484301) (lf 1130534364192292972) (lf 16980484301) (lf 16980484301)) (lf 3359103)) (node (node (lf 319525) (lf 1144037460319125600) (lf 319525) (lf 319525)) (node (lf 48933972254741) (lf 1135030259721961526) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086116386390070) (lf 127550328864790) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 85766403784732)) (node (node (lf 11437260579116744491030) (lf 9298059818845317169180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820749) (lf 137999849668616) (lf 6241820749) (lf 6241820749)) (lf 3178761) (lf 95668450803758))) (node (node (node (lf 4630585349) (lf 1008923970718318659) (lf 4630585349) (lf 4630585349)) (node (lf 1630279) (lf 8265105202209998159902) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1130512371275055172) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 1269787) (lf 9664315444) (lf 1269787) (lf 1269787)) (node (lf 8707800064226900869260) (lf 900815588220796974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 127550328324104) (lf 17114718383) (lf 17114718383)) (lf 107213927612460)) (node (node (lf 15772000427) (lf 774704901438930972) (lf 15772000427) (lf 15772000427)) (node (lf 65426915254355) (lf 117653516173376) (lf 65426915254355) (lf 65426915254355)) (node (lf 140753999134952) (lf 1153055656032239652) (lf 140753999134952) (lf 140753999134952)) (lf 1134996726765027356)) (node (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 138005084798984) (lf 1826911) (lf 1826911)) (lf 3391773) (lf 123151745310772))) (node (node (node (lf 1006739467) (lf 900805697045331996) (lf 1006739467) (lf 1006739467)) (node (lf 40136939708425) (lf 918828887084367916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 108862053744710) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 86441664369572064459407374) (lf 9664315456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100949364644899552838074382) (lf 123151745204276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753462165712) (lf 1044943972181000200) (lf 140753462165712) (lf 140753462165712)) (lf 109964250185800)) (node (node (lf 1062944631225090188) (lf 7822203199355556839452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513899808129212) (lf 1044942872669519940) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 918821190502998046)) (node (node (lf 8389107741) (lf 9371720695450234617886) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 1071941932861472780) (lf 17114587295) (lf 17114587295)) (lf 3424565) (lf 13086867520))) (node (node (node (lf 6346382602072256233604) (lf 954849992085504030) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57730333745161) (lf 9371864818334892130348) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 140751448006736) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 1400995) (lf 1008918476381487180) (lf 1400995) (lf 1400995)) (node (lf 1008921229187940496) (lf 1008923970718318644) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724936101522781798452) (lf 76971719704588) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 139648916652158)) (node (node (lf 385069) (lf 1008892084880850972) (lf 385069) (lf 385069)) (node (lf 1810587) (lf 9372081013107238862932) (lf 1810587) (lf 1810587)) (lf 17249067233) (lf 1144021518340046878)) (node (node (lf 17114325151) (lf 1134993975837884446) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 17180876820) (lf 843877) (lf 843877)) (lf 3506497) (lf 954873085252239432)))) (node (node (node (node (lf 1335429) (lf 138546787237955) (lf 1335429) (lf 1335429)) (node (lf 117111747322053) (lf 918821190637289502) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 91269867700262) (lf 7852630117) (lf 7852630117)) (lf 3539279)) (node (node (lf 5570207763) (lf 900815592649981998) (lf 5570207763) (lf 5570207763)) (node (lf 59928820162629) (lf 95662746550318) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 140753863925876) (lf 139104127590573) (lf 139104127590573)) (lf 3473791)) (node (node (lf 860199) (lf 711654506521411612) (lf 860199) (lf 860199)) (node (lf 102762089264516544363790356) (lf 954873077803057216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 9002758795676143108132) (lf 17114783975) (lf 17114783975)) (lf 918841536836894748)) (node (node (lf 1007677) (lf 8265060165114212745244) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 138001997414408) (lf 6241755165) (lf 6241755165)) (lf 3178765) (lf 1135002774548742190))) (node (node (node (lf 11074117765) (lf 1135030259721961507) (lf 11074117765) (lf 11074117765)) (node (lf 98531217821732469624815622) (lf 9372080983420424912926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 138001863344196) (lf 7047274567) (lf 7047274567)) (lf 3227993)) (node (node (lf 1302683) (lf 138548129792052) (lf 1302683) (lf 1302683)) (node (lf 61028331806795) (lf 9371846805035894243374) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040960209) (lf 140748494503944) (lf 16040960209) (lf 16040960209)) (lf 10939924532)) (node (node (lf 7315234859) (lf 774704903049543708) (lf 7315234859) (lf 7315234859)) (node (lf 65426781003799) (lf 963886874261880896) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089211) (lf 1044926379995103270) (lf 2089211) (lf 2089211)) (lf 1144000075715338268)) (node (node (lf 2056363) (lf 9372080982320913285148) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 17180876808) (lf 6510338079) (lf 6510338079)) (lf 3522845) (lf 109964249595958))) (node (node (node (lf 5033287691) (lf 963856091828633628) (lf 5033287691) (lf 5033287691)) (node (lf 57730333745223) (lf 1008900880973955116) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 1130533262130511942) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228003)) (node (node (lf 1302673) (lf 138548129792064) (lf 1302673) (lf 1302673)) (node (lf 53331750412361) (lf 116553870213172) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 1044949469739221000) (lf 16577896691) (lf 16577896691)) (lf 9664315459)) (node (node (lf 3154468903) (lf 9371729701549977747484) (lf 3154468903) (lf 3154468903)) (node (lf 1549291054346960968) (lf 1008918473160114252) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14093884496544902398014) (lf 936857580050448454) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 954849988058832926)) (node (node (lf 4362592311) (lf 7527055295275178770462) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 1130494775464869902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031) (lf 117658683621440))) (node (node (node (lf 7527046286980976582788) (lf 1144001176435408926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 128107132035269) (lf 1144008871808450604) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429645) (lf 134148673929304) (lf 68726792429645) (lf 68726792429645)) (lf 3252619)) (node (node (lf 94569074278532) (lf 117657408553038) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933395) (lf 109955995140150) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 1044912086343942156) (lf 16980549861) (lf 16980549861)) (lf 711654507528044572)) (node (node (lf 167130062766124) (lf 918820090991345692) (lf 167130062766124) (lf 167130062766124)) (node (lf 1826971) (lf 10402881544) (lf 1826971) (lf 1826971)) (lf 17249050849) (lf 94568939257900)) (node (node (lf 581699) (lf 86866653528094) (lf 581699) (lf 581699)) (node (lf 942147) (lf 747687708499165220) (lf 942147) (lf 942147)) (lf 3227973) (lf 1135017070347386952)))) (node (node (node (node (lf 1335431) (lf 963886874261880899) (lf 1335431) (lf 1335431)) (node (lf 117111478853765) (lf 9371864810638310735902) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733)) (lf 3293523)) (node (node (lf 29139004465157) (lf 963865987433283630) (lf 29139004465157) (lf 29139004465157)) (node (lf 100344827939109294114947140) (lf 900815587818078254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324303) (lf 882782497342062600) (lf 69826438324303) (lf 69826438324303)) (lf 89620667826204)) (node (node (lf 7046733833) (lf 7526983236581629083676) (lf 7046733833) (lf 7046733833)) (node (lf 134705007206597) (lf 1144024264971190336) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323415) (lf 9076689887159191650340) (lf 140204310323415) (lf 140204310323415)) (lf 954848888547205148)) (node (node (lf 1564861) (lf 963856087936253980) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 16845045768) (lf 16980386013) (lf 16980386013)) (lf 3162383) (lf 4496818228))) (node (node (node (lf 4764803079) (lf 1144052852273938499) (lf 4764803079) (lf 4764803079)) (node (lf 963880284776317062) (lf 8264925065921484406828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1130533261996294212) (lf 7986798663) (lf 7986798663)) (lf 3391835)) (node (node (lf 10478164998020038606868) (lf 112159850332214) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 61028197556295) (lf 1008901980485697582) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248919785) (lf 140748628738056) (lf 17248919785) (lf 17248919785)) (lf 9664225334)) (node (node (lf 7315234853) (lf 9297933718055750565916) (lf 7315234853) (lf 7315234853)) (node (lf 135804653068487) (lf 1008923970718318656) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347516) (lf 1153055656166457382) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 783713201077731358)) (node (node (lf 4362575917) (lf 774706001621647390) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 738675560435449868) (lf 8523604047) (lf 8523604047)) (lf 3473695) (lf 138546787147830))) (node (node (node (lf 42333143932933) (lf 774706006990356510) (lf 42333143932933) (lf 42333143932933)) (node (lf 57729796874309) (lf 900814488709169196) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 140754334302278) (lf 15638241481) (lf 15638241481)) (lf 3195245)) (node (node (lf 15100780689) (lf 954873081829687368) (lf 15100780689) (lf 15100780689)) (node (lf 14027432137) (lf 139646432968756) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 17180590088) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117658684096598)) (node (node (lf 7449468943) (lf 85767141883932) (lf 7449468943) (lf 7449468943)) (node (lf 778315) (lf 9371954907919625748556) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 140750776631366) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1008893184392323102)) (node (node (lf 4228309039) (lf 9371729702649489375262) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 1130531059349127182) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035) (lf 123158389325888))) (node (node (node (lf 43432789794823) (lf 94567664189484) (lf 43432789794823) (lf 43432789794823)) (node (lf 127556839325892) (lf 9371954890327439704108) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980484331) (lf 1062977065811017832) (lf 16980484331) (lf 16980484331)) (lf 3219847)) (node (node (lf 1026915284114751620) (lf 963886878154211412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 123151745286198) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 107758045659156) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 783712101566103580)) (node (node (lf 133052920774802) (lf 1008892084880932892) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056395) (lf 85221680726024) (lf 2056395) (lf 2056395)) (lf 3227907) (lf 94568939372588)) (node (node (lf 1630403) (lf 918821190502973470) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (lf 3162439) (lf 954875276826345539))))) (node (node (node (node (node (lf 548869) (lf 1008918479804039244) (lf 548869) (lf 548869)) (node (lf 55531042086981) (lf 1134993975837982750) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 140748495478820) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 96217938927759) (lf 963864887921655852) (lf 96217938927759) (lf 96217938927759)) (node (lf 5302214667) (lf 95662746533934) (lf 5302214667) (lf 5302214667)) (node (lf 16980484325) (lf 140753058619496) (lf 16980484325) (lf 16980484325)) (lf 3473789)) (node (node (lf 126455515504802) (lf 1135024763506229334) (lf 126455515504802) (lf 126455515504802)) (node (lf 46734814781461) (lf 123151745400886) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975162423) (lf 1107975676205760534) (lf 69826975162423) (lf 69826975162423)) (lf 107212853133340)) (node (node (lf 11363716799950764785684) (lf 7822320292945868685340) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510321741) (lf 90170355646472) (lf 6510321741) (lf 6510321741)) (lf 3482023) (lf 1144008874291871788))) (node (node (node (lf 1089541) (lf 1135023667417153620) (lf 1089541) (lf 1089541)) (node (lf 8412634141899923931268) (lf 1144001175227056158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 891820483057057819) (lf 15906676901) (lf 15906676901)) (lf 3473749)) (node (node (lf 30238650327047) (lf 9664200756) (lf 30238650327047) (lf 30238650327047)) (node (lf 130305886822541) (lf 1008901980485582894) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 127550328307720) (lf 16040943791) (lf 16040943791)) (lf 107212988088350)) (node (node (lf 7181017131) (lf 9371657643955939688476) (lf 7181017131) (lf 7181017131)) (node (lf 1098999269653364932) (lf 1135019264605519936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105589) (lf 1107975676206186532) (lf 2105589) (lf 2105589)) (lf 1008895937198424092)) (node (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 130852286480392) (lf 14832738461) (lf 14832738461)) (lf 3162391) (lf 117653516083252))) (node (node (node (lf 13355835527) (lf 85771571068956) (lf 13355835527) (lf 13355835527)) (node (lf 44535120453701) (lf 900814488306368556) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 140754334285892) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 10551816850382935736334) (lf 139647641436214) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 100949364581849158054887438) (lf 9298167915131978907694) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 140753462198504) (lf 140750642249736) (lf 140753462198504) (lf 140753462198504)) (lf 13087408192)) (node (node (lf 130304812884109) (lf 7379481341585722294300) (lf 130304812884109) (lf 130304812884109)) (node (lf 135254830145734) (lf 918844280381472840) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445872513900345131228) (lf 936856480538820676) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 86865915412510)) (node (node (lf 8389107765) (lf 7895981169550786134046) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1044920335097200652) (lf 15101321375) (lf 15101321375)) (lf 3326257) (lf 112163272884288))) (node (node (node (lf 112711552868493) (lf 900806796556959774) (lf 112711552868493) (lf 112711552868493)) (node (lf 57730333810761) (lf 7896125292435443646508) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1062963871671484496) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 417827) (lf 112159850348620) (lf 417827) (lf 417827)) (node (lf 123709085524113) (lf 117653516173364) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329300533) (lf 1044912086343385100) (lf 68727329300533) (lf 68727329300533)) (lf 138549405024380)) (node (node (lf 1071952929991475342) (lf 900805692213346332) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810643) (lf 8265105231896812109908) (lf 1810643) (lf 1810643)) (node (lf 17249067261) (lf 1153049061915164752) (lf 17249067261) (lf 17249067261)) (lf 1135014319085289502)) (node (node (lf 8523341855) (lf 86866653511710) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 91269867290644) (lf 17248821469) (lf 17248821469)) (lf 3375425) (lf 918844280247222339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653516173379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97926681079912863791333380) (lf 7822320294045380313118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 14026940557) (lf 95667175718958) (lf 14026940557) (lf 14026940557)) (node (lf 1679437) (lf 1144009971319865390) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 140753327054956) (lf 16980484269) (lf 16980484269)) (lf 3383707)) (node (node (lf 2617548809) (lf 1144052853481914492) (lf 2617548809) (lf 2617548809)) (node (lf 64327403610133) (lf 1144037459110920246) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 1108013059601661974) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 900805692213452828)) (node (node (lf 11437512784544503578662) (lf 9371846795140289593372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389369941) (lf 107762541953032) (lf 8389369941) (lf 8389369941)) (lf 3211529) (lf 95668450885678))) (node (node (node (lf 1409392645) (lf 1135024762163740739) (lf 1409392645) (lf 1409392645)) (node (lf 47834058006599) (lf 9298122870339612098590) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 936856485035114564) (lf 1892455) (lf 1892455)) (lf 3539287)) (node (node (lf 237595) (lf 116557896908852) (lf 237595) (lf 237595)) (node (lf 8707854109071898132620) (lf 7822320302841473335342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 891802890870751240) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 95668451541038)) (node (node (lf 15772016811) (lf 774704902110019612) (lf 15772016811) (lf 15772016811)) (node (lf 65426915254343) (lf 123151745400896) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 1153056755543883812) (lf 1024123) (lf 1024123)) (lf 1134992876326379548)) (node (node (lf 1466539) (lf 9298122869240100470812) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 135250333057032) (lf 6510338135) (lf 6510338135)) (lf 3440925) (lf 123158389325876))) (node (node (node (lf 2885787659) (lf 918820095554846748) (lf 2885787659) (lf 2885787659)) (node (lf 48933703852103) (lf 94563235004460) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 138001997561926) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 999903581552459918) (lf 116557896908864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1712209) (lf 109955995140148) (lf 1712209) (lf 1712209)) (node (lf 140753327947984) (lf 1107994367903711240) (lf 140753327947984) (lf 140753327947984)) (lf 112159850332227)) (node (node (lf 1062952877763674252) (lf 7895990175650529263644) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287332425) (lf 9298167929425630068808) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 1071964470836396100) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 918841536971112478)) (node (node (lf 12684992669) (lf 783713200071098398) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446814) (lf 1130534357749841932) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473717) (lf 116559171977280))) (node (node (node (lf 7526974222789667537028) (lf 963857191340261406) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 114912455614661) (lf 963864884029276204) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 140754334384208) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195253)) (node (node (lf 1466531) (lf 1135019265948090444) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 1135030259721961524) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 1044912086343401484) (lf 16980549875) (lf 16980549875)) (lf 139647641436227)) (node (node (lf 4362461229) (lf 1134992876326273052) (lf 4362461229) (lf 4362461229)) (node (lf 1827027) (lf 9298167937122211463254) (lf 1827027) (lf 1827027)) (lf 17249067233) (lf 783720904101576748)) (node (node (lf 175926223028284) (lf 1144001175226843166) (lf 175926223028284) (lf 175926223028284)) (node (lf 827459) (lf 90170355646486) (lf 827459) (lf 827459)) (lf 3522881) (lf 963880284506996808)))) (node (node (node (node (lf 1597573) (lf 138551552344142) (lf 1597573) (lf 1597573)) (node (lf 125907840344261) (lf 7822338308443889827870) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1044926383417786406) (lf 7315693637) (lf 7315693637)) (lf 3178833)) (node (node (lf 5570224147) (lf 918829991159496750) (lf 5570224147) (lf 5570224147)) (node (lf 44535388872717) (lf 1008901980485500974) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 140753998143606) (lf 139104127393965) (lf 139104127393965)) (lf 3506559)) (node (node (lf 7046750217) (lf 711654506655629340) (lf 7046750217) (lf 7046750217)) (node (lf 102762974726248130400632852) (lf 963880277192015936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 1153012775078117412) (lf 17114783959) (lf 17114783959)) (lf 85767142006812)) (node (node (lf 516123) (lf 9298077833243826683932) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 114359611817992) (lf 8389369885) (lf 8389369885)) (lf 3195149) (lf 1135002771931029550))) (node (node (node (lf 13221601413) (lf 1135030259721961539) (lf 13221601413) (lf 13221601413)) (node (lf 127008023060679) (lf 783720896652492844) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1044942876092203076) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 1269907) (lf 139647641436212) (lf 1269907) (lf 1269907)) (node (lf 61028331806791) (lf 7822338317239982850094) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936169) (lf 891803990382395400) (lf 17248936169) (lf 17248936169)) (lf 9664225332)) (node (node (lf 59926403964965) (lf 7822194192156302082076) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426780905495) (lf 1008922871206674496) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 140748629147686) (lf 2056435) (lf 2056435)) (lf 1144021518205829148)) (node (node (lf 9224227824150015983770) (lf 6420241643651337650206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 17181925384) (lf 6376054863) (lf 6376054863)) (lf 3359007) (lf 116553870237750))) (node (node (node (lf 9597722763) (lf 1008892088102420508) (lf 9597722763) (lf 9597722763)) (node (lf 48933166964745) (lf 1135001672419377196) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908967) (lf 1130534361642156102) (lf 1908967) (lf 1908967)) (lf 3309923)) (node (node (lf 1843359) (lf 139647641436224) (lf 1843359) (lf 1843359)) (node (lf 53331750395977) (lf 117653516058676) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 140751447654408) (lf 16443662547) (lf 16443662547)) (lf 116559172468820)) (node (node (lf 7449468971) (lf 85766202359836) (lf 7449468971) (lf 7449468971)) (node (lf 778333) (lf 8265096220299510841420) (lf 778333) (lf 778333)) (node (lf 14093884496544365527102) (lf 8560226107782356140102) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 954870333990141982)) (node (node (lf 4362592303) (lf 783713201815928862) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 882790748645785614) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183) (lf 117653516083264))) (node (node (node (lf 1171471) (lf 783720902826508332) (lf 1171471) (lf 1171471)) (node (lf 1044949476249747652) (lf 8265096202707324796972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792429613) (lf 17181139032) (lf 68726792429613) (lf 68726792429613)) (lf 3342711)) (node (node (lf 125355869642914) (lf 123154966773838) (lf 125355869642914) (lf 125355869642914)) (node (lf 102158438002440724053245970) (lf 112155286831158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 140746884317196) (lf 16980549845) (lf 16980549845)) (lf 878288799225069596)) (node (node (lf 3691421747) (lf 85767141982236) (lf 3691421747) (lf 3691421747)) (node (lf 1728715) (lf 108862054031430) (lf 1728715) (lf 1728715)) (lf 2105569) (lf 900814488306475052)) (node (node (lf 614467) (lf 1008893184392478750) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741) (lf 1144024264971190339)))) (node (node (node (node (lf 1597575) (lf 963886881576763476) (lf 1597575) (lf 1597575)) (node (lf 125908377247941) (lf 954849988058923038) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1071947981182058534) (lf 15638241477) (lf 15638241477)) (lf 3342675)) (node (node (lf 46731190509573) (lf 1008901983707070510) (lf 46731190509573) (lf 46731190509573)) (node (lf 100344237589254090412032012) (lf 918829986595995694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291535) (lf 76971719622664) (lf 69826438291535) (lf 69826438291535)) (lf 85771571191836)) (node (node (lf 860169) (lf 711654508266242076) (lf 860169) (lf 860169)) (node (lf 1098999269653364932) (lf 112155421147200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050111280365782) (lf 8560226089090658467876) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 954870333855924252)) (node (node (lf 1548467) (lf 1008892084881047580) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 127553751547912) (lf 14832804045) (lf 14832804045)) (lf 3244303) (lf 13086752820))) (node (node (node (lf 1543626759) (lf 1144052856904466556) (lf 1543626759) (lf 1543626759)) (node (lf 1035937878814244998) (lf 94562295382060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1071964473856475204) (lf 6912794663) (lf 6912794663)) (lf 3473755)) (node (node (lf 10478164998020038606860) (lf 9664315446) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 61028197556239) (lf 1144009971320078382) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906709713) (lf 891820483057057800) (lf 15906709713) (lf 15906709713)) (lf 13087408182)) (node (node (lf 7315234829) (lf 9371720694350722990108) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951430) (lf 1135024762163740736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050675216444) (lf 7674737355146901635140) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 86865915314206)) (node (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 747682759690207244) (lf 6375989279) (lf 6375989279)) (lf 3490079) (lf 109962102112320))) (node (node (node (lf 42334217805837) (lf 783713206245113886) (lf 42334217805837) (lf 42334217805837)) (node (lf 44535120437257) (lf 7896107278036934131756) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908937) (lf 114359611883600) (lf 1908937) (lf 1908937)) (lf 3244397)) (node (node (lf 1843345) (lf 963880281084444744) (lf 1843345) (lf 1843345)) (node (lf 114912724066449) (lf 918844280247222324) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 1108013059601661960) (lf 2007157) (lf 2007157)) (lf 117657408553027)) (node (node (lf 61026049810447) (lf 1008892084880834588) (lf 61026049810447) (lf 61026049810447)) (node (lf 680011) (lf 1008922871206674510) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 9076843028238220197958) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1008893184392585246)) (node (node (lf 4228309023) (lf 86865042898974) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401323098192) (lf 1130533258372415502) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391803) (lf 138549404860480))) (node (node (node (lf 43433863667727) (lf 900814493138354220) (lf 43433863667727) (lf 43433863667727)) (node (lf 127557309112518) (lf 95661135921198) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726093) (lf 1130533264412213352) (lf 15906726093) (lf 15906726093)) (lf 3375485)) (node (node (lf 1368103) (lf 1008922874427998292) (lf 1368103) (lf 1368103)) (node (lf 16309215443) (lf 138546787123254) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1044942872669356052) (lf 2023543) (lf 2023543)) (lf 89620667072540)) (node (node (lf 64324987412501) (lf 1134992876326354972) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663131) (lf 137998238859272) (lf 1663131) (lf 1663131)) (lf 3260675) (lf 107213927071788)) (node (node (lf 1663171) (lf 86866653610014) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1044925283906158628) (lf 1876163) (lf 1876163)) (lf 3227975) (lf 954875284275494988))))) (node (node (node (node (node (lf 90119) (lf 1135019264605519939) (lf 90119) (lf 90119)) (node (lf 46734412128261) (lf 1144001175226941470) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 140748495216676) (lf 1892515) (lf 1892515)) (lf 3440973)) (node (node (lf 711647915559436422) (lf 1008900884195442732) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99740291179273090748661770) (lf 954858784151732270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 140754334580840) (lf 15906676941) (lf 15906676941)) (lf 3506557)) (node (node (lf 126455045701766) (lf 1144031962760986710) (lf 126455045701766) (lf 126455045701766)) (node (lf 64327135158293) (lf 1008922871206674486) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 140748494503958) (lf 69826975031351) (lf 69826975031351)) (lf 85766202220572)) (node (node (lf 65424633258007) (lf 7896107269240841109532) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 137999715434504) (lf 8389402717) (lf 8389402717)) (lf 3514795) (lf 1144008871808360492))) (node (node (node (lf 872488965) (lf 1144030862041055299) (lf 872488965) (lf 872488965)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845)) (lf 3490133)) (node (node (lf 47832447049751) (lf 109960827043892) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707854109071898132676) (lf 1135002771931004974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 108856348950536) (lf 17114718439) (lf 17114718439)) (lf 94568939913260)) (node (node (lf 90068884478223274941366282) (lf 6420241642551826022428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134155184283844) (lf 1144026463994478656) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007273) (lf 9003056033251550101540) (lf 2007273) (lf 2007273)) (lf 1008892084880957468)) (node (node (lf 1564843) (lf 9298113862040845713436) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 138004682096648) (lf 16980353181) (lf 16980353181)) (lf 3326231) (lf 117660831105076))) (node (node (node (lf 13356032135) (lf 85771571085340) (lf 13356032135) (lf 13356032135)) (node (lf 48933166964805) (lf 1008900880973873196) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 936857584546742342) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 10551960982613777399830) (lf 109960827043904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100949364644900102929465358) (lf 9371954891426951331886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130857723298000) (lf 936857579513495560) (lf 130857723298000) (lf 130857723298000)) (lf 109960827043875)) (node (node (lf 846771849111306380) (lf 7527055294175667142684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1108007568553951430) (lf 8265096218100487585864) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131196) (lf 8560226106682844512324) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 900827138461597726)) (node (node (lf 4094009373) (lf 8264916051025648255006) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (lf 3375413) (lf 5235015715))) (node (node (node (lf 95118293049477) (lf 918821195066474526) (lf 95118293049477) (lf 95118293049477)) (node (lf 48933703852041) (lf 8265060173910305767468) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1130537660848177232) (lf 15906726091) (lf 15906726091)) (lf 3309935)) (node (node (lf 1351843) (lf 954875280852942924) (lf 1351843) (lf 1351843)) (node (lf 14027399313) (lf 123151745400884) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1071933684510261260) (lf 68727329169461) (lf 68727329169461)) (lf 138548129792067)) (node (node (lf 1071961176664260750) (lf 85767141900316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810635) (lf 9298167936022699835476) (lf 1810635) (lf 1810635)) (node (lf 141304359002337) (lf 1108013059601662040) (lf 141304359002337) (lf 141304359002337)) (lf 1144003926154002462)) (node (node (lf 12819226783) (lf 954849988058710046) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 138002668584980) (lf 17248821457) (lf 17248821457)) (lf 3408193) (lf 918844288233209928)))) (node (node (node (node (lf 1106053) (lf 117660831105102) (lf 1106053) (lf 1106053)) (node (lf 97926681115941660810297348) (lf 8265042151815214858270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 936839992360697894) (lf 7315726437) (lf 7315726437)) (lf 3408207)) (node (node (lf 114358941237388) (lf 95667175735342) (lf 114358941237388) (lf 114358941237388)) (node (lf 44535388921869) (lf 95661807026222) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 140754334613612) (lf 15906480301) (lf 15906480301)) (lf 3408255)) (node (node (lf 7046750245) (lf 6346391615862070296604) (lf 7046750245) (lf 7046750245)) (node (lf 64327135043605) (lf 918844280247222336) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 7305658340891777351716) (lf 17114783987) (lf 17114783987)) (lf 900827138327379996)) (node (node (lf 11437512784544503578646) (lf 918820091125661724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 138001863180296) (lf 6241820701) (lf 6241820701)) (lf 3293449) (lf 95662008434734))) (node (node (node (lf 4630618117) (lf 1135024766928781398) (lf 4630618117) (lf 4630618117)) (node (lf 56630151012359) (lf 9298167906335885885470) (lf 56630151012359) (lf 56630151012359)) (node (lf 7449944167) (lf 1130517868833275972) (lf 7449944167) (lf 7449944167)) (lf 3178841)) (node (node (lf 253979) (lf 117657408553012) (lf 253979) (lf 253979)) (node (lf 8707854107422429315212) (lf 7896107279136445759534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 936838887815544840) (lf 16040960233) (lf 16040960233)) (lf 95667175841838)) (node (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 138546787237952) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 882796792335859750) (lf 1040507) (lf 1040507)) (lf 1135014318951071772)) (node (node (lf 1466523) (lf 9298167905236374257692) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 138005219033096) (lf 6510338127) (lf 6510338127)) (lf 3473693) (lf 139646432993332))) (node (node (node (lf 5033271307) (lf 85771571281948) (lf 5033271307) (lf 5033271307)) (node (lf 57729796874311) (lf 954857684640202796) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1044943975603830854) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 1302685) (lf 117657408553024) (lf 1302685) (lf 1302685)) (node (lf 44535523156041) (lf 112155286831156) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 140750776483848) (lf 7986913395) (lf 7986913395)) (lf 112163273441356)) (node (node (lf 1062952877763625100) (lf 8264925057125391384604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549287205854937160) (lf 9371954905720602493000) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2089087) (lf 140750642413636) (lf 2089087) (lf 2089087)) (lf 86866653634590)) (node (node (lf 16980091053) (lf 783713200205316126) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 140754333827084) (lf 1843297) (lf 1843297)) (lf 3506485) (lf 116553870237760))) (node (node (node (lf 7527046286980976582794) (lf 1008893187614048286) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128106595147973) (lf 1008900880974069804) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 127553751547992) (lf 1941613) (lf 1941613)) (lf 3342709)) (node (node (lf 3557138469) (lf 1144026465202847820) (lf 3557138469) (lf 3557138469)) (node (lf 5839167571) (lf 1144037459110920244) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 8560036924712169029644) (lf 16443662549) (lf 16443662549)) (lf 139651064135806)) (node (node (lf 532527) (lf 1144000075715231772) (lf 532527) (lf 532527)) (node (lf 1827019) (lf 9371954913417183887446) (lf 1827019) (lf 1827019)) (lf 2105597) (lf 878297596391964716)) (node (node (lf 1597507) (lf 900806791724974110) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 91269867290646) (lf 876647) (lf 876647)) (lf 3547567) (lf 1008916280780783688)))) (node (node (node (node (lf 1138823) (lf 139646433083459) (lf 1138823) (lf 1138823)) (node (lf 112713432342661) (lf 8265060166213724373022) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (lf 3211601)) (node (node (lf 29139004465171) (lf 95667175931950) (lf 29139004465171) (lf 29139004465171)) (node (lf 59928820162573) (lf 1135002771930923054) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 76967156219912) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539327)) (node (node (lf 303113) (lf 711654507326717980) (lf 303113) (lf 303113)) (node (lf 102762974726246480931749908) (lf 1008916274136809536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 891802892078989348) (lf 16577781975) (lf 16577781975)) (lf 107212853329948)) (node (node (lf 1007679) (lf 9371864809538799108124) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 138002668584968) (lf 15101305045) (lf 15101305045)) (lf 3244301) (lf 1135014320159031342))) (node (node (node (lf 13221798021) (lf 1144037459110920259) (lf 13221798021) (lf 13221798021)) (node (lf 118210990497927) (lf 783720897457799212) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1130531062973005892) (lf 7986864231) (lf 7986864231)) (lf 3293529)) (node (node (lf 1269899) (lf 9664200758) (lf 1269899) (lf 1269899)) (node (lf 44535523106831) (lf 8265060175009817395246) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 936839987327189000) (lf 16040927441) (lf 16040927441)) (lf 13087408180)) (node (node (lf 59926403964941) (lf 7895981168451274506268) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151174) (lf 1135023662652096576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 9003056034351061729318) (lf 2056427) (lf 2056427)) (lf 774708756708950046)) (node (node (lf 1548349) (lf 774706000816341022) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 698136016963354636) (lf 8523604055) (lf 8523604055)) (lf 3408159) (lf 117653516083254))) (node (node (node (lf 1155085) (lf 1134992877669023772) (lf 1155085) (lf 1155085)) (node (lf 57729259986953) (lf 1144008871808335916) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 140750777180230) (lf 15638257865) (lf 15638257865)) (lf 3211625)) (node (node (lf 1286289) (lf 918844284810657864) (lf 1286289) (lf 1286289)) (node (lf 1513254010252525640) (lf 123151745286196) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577880243) (lf 127550328864776) (lf 16577880243) (lf 16577880243)) (lf 116557896908867)) (node (node (lf 3154436111) (lf 900805692213329948) (lf 3154436111) (lf 3154436111)) (node (lf 761931) (lf 8265105227498765598796) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 1153035867104346182) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 963857187447791646)) (node (node (lf 4362592287) (lf 7822203200455068467230) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 1130511268139532302) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424567) (lf 123156241842240))) (node (node (node (lf 25840603750411) (lf 94567664091180) (lf 25840603750411) (lf 25840603750411)) (node (lf 114362699792580) (lf 8265105209906579554348) (lf 114362699792580) (lf 114362699792580)) (node (lf 68726792233005) (lf 17180876888) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 138548129792078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430150867) (lf 5235015734) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1153049057351761932) (lf 16443547861) (lf 16443547861)) (lf 774708756574732316)) (node (node (lf 3557187603) (lf 954848888547180572) (lf 3557187603) (lf 3557187603)) (node (lf 2056403) (lf 85221546491912) (lf 2056403) (lf 2056403)) (lf 3162371) (lf 918828892922937388)) (node (node (lf 680003) (lf 1144001175226859550) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 882795697320525860) (lf 1892581) (lf 1892581)) (lf 3293509) (lf 1144024269602144328)))) (node (node (node (node (lf 1335435) (lf 1008922871206674499) (lf 1335435) (lf 1335435)) (node (lf 117111747289221) (lf 963857187447881758) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 140748629696550) (lf 15638241445) (lf 15638241445)) (lf 3375445)) (node (node (lf 46732801187861) (lf 1135002773273673774) (lf 46732801187861) (lf 46732801187861)) (node (lf 100344827939109294114947084) (lf 95662746632238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 1044912086343319560) (lf 69826438094895) (lf 69826438094895)) (lf 107212853870620)) (node (node (lf 1400875) (lf 7822131141761518780444) (lf 1400875) (lf 1400875)) (node (lf 120960574963908) (lf 954875276826345536) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023669) (lf 1153035864822644772) (lf 2023669) (lf 2023669)) (lf 963859940924637212)) (node (node (lf 1548459) (lf 1134992876326469660) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 138004279394312) (lf 16980353237) (lf 16980353237)) (lf 3326223) (lf 109964249595956))) (node (node (node (lf 4764852231) (lf 711654512695427100) (lf 4764852231) (lf 4764852231)) (node (lf 8486466154191170060422) (lf 918828887084269612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1130534361507938372) (lf 16040927463) (lf 16040927463)) (lf 3490139)) (node (node (lf 85837127663780156267462668) (lf 116557896908854) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 61028197523471) (lf 8265096203806836424750) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919761) (lf 936856480001851400) (lf 17248919761) (lf 17248919761)) (lf 9664200739)) (node (node (lf 59926403915789) (lf 783712100559470620) (lf 59926403915789) (lf 59926403915789)) (node (lf 122060220809414) (lf 1135030259721961536) (lf 122060220809414) (lf 122060220809414)) (node (lf 14020088513050138345532) (lf 891820484265033796) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 107212987334686)) (node (node (lf 8389140541) (lf 7527046288075924013086) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 882790748511567884) (lf 8523603999) (lf 8523603999)) (lf 3522847) (lf 109964249595968))) (node (node (node (lf 9887797121270128132100) (lf 86871082696734) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 57730333745221) (lf 9371846803936382615596) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 138002668650576) (lf 7449976939) (lf 7449976939)) (lf 3309933)) (node (node (lf 123155906789520) (lf 1008916277358231624) (lf 123155906789520) (lf 123155906789520)) (node (lf 15101206733) (lf 1008916274136809524) (lf 15101206733) (lf 15101206733)) (node (lf 68727329415253) (lf 140753058463752) (lf 68727329415253) (lf 68727329415253)) (lf 117660831580246)) (node (node (lf 131403384938639) (lf 1134992876326256668) (lf 131403384938639) (lf 131403384938639)) (node (lf 1007699) (lf 1008923970718318670) (lf 1007699) (lf 1007699)) (node (lf 9445881521099197104318) (lf 1153049061244076102) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1008913529518686238)) (node (node (lf 8523341879) (lf 86865713987614) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 1071941932995690510) (lf 15101321425) (lf 15101321425)) (lf 3506491) (lf 138546787147840))) (node (node (node (lf 9961593105863866925062) (lf 918828891647868972) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 127557309112516) (lf 95661807009838) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726061) (lf 1071984265065775208) (lf 15906726061) (lf 15906726061)) (lf 3391869)) (node (node (lf 3691372583) (lf 1135023663994601556) (lf 3691372583) (lf 3691372583)) (node (lf 14430134419) (lf 139646432968758) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 127550328864788) (lf 69826975260759) (lf 69826975260759)) (lf 85766403686428)) (node (node (lf 64324987297813) (lf 1144000075715313692) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 10402037768) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443) (lf 954857684640227372)) (node (node (lf 1728707) (lf 954849988058808350) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131)) (lf 3293511) (lf 963882476215304259))))))
set_option maxRecDepth 524288 in
private def p22871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fe1b683208b47112c6df400d8b4600320bdc45102f518f61c48dd4821303a4084463b8a6e35aa0a7c1f9029d08ce0f982328c7314b46ee454185a237a205dc0ad0175031605780c4819302bc06440f18a5a1502070c0e101e102f605680bc817f02b405f420983e20822105c1f1041508460f88210819702bc06540c7815e031a2abc52f0aad154e29785528aa314bc2a8453d8a5a14f229fc52d0a7d155629785548bdf097c6fc45bf8bde16fa2d9c5ef0b65180e32686028c4f1934325460b8c9a189a2f1c64d0c1516062f185808b8b178c2e2459f8bc6167a2c8c5e30b21177632185dc8b87190c2e1457f8c8615fa31bc6430c6d17fe32185fe8b33190c2cc46098cd618222e5c6770b95180634086008afb1a042be46058d02181230cc68d0c31174e34685d2850f19cc14341278ce6049a2cac67b0b29177e33c85de8aef19e42bb43f58caa0fd230ec65307e90d8632083608c3718f41b046198c720d82301c63f06c1180631d836085eb187417a45df8c320bd22eec61b05e90a1e30082868b87180c14341998bbe06622bec5dd0331049e2e18126801b15f4006457b8af600322bbc577001915fe2bf800c8b0316040064de3889208e26d5c03f1b5508f60fd823c81f7039c07d443d8a6a37ca020c0410879371e0598de68a9714c42a54db3877a378a2afc0e71b8d0c6e0fc831a89b714d426d45598a6615622aec5330ab91526299855e820b03a4082428b83fa0a2a060c0b1018103e607380f881eb039c07a40f781ce03da081c0e90205088e0fc8222845307e4114446d8a6e11b22a3c5310a9115162988546847f14c42a2417b83f608fa076c0ed02f50c060ff8300819b02cc066454d8a6215326bec1cb1af908960fc8224844307e411040738a6601ca6c5c0471b6519960fc866485470e8c6c5414f854608920a5c14b033e053a6fcc0311bf137362248dc08be3108c2f845a7878e3732286c50d1c12169a70dc65908a5386613f8dc09c2f03a42278104820f03a408346218d0218826fcc1f1082237e268ec0c301bd083e0f8820e995f32bc08e8d1c820f113c0834e15808e36d2709c39d064137461d88dd09c23117c250465b8cf6196a2cdc6790b35198e33986629c1f04f420a82991c19176e34685db033136ae21c82bf04610c9e0748daa86470c8c1b28326844f07e41134d1f80fe16742fe463186ea0dbc19e45a58cf216922f8c1f9006a347a1a9c5f1061619ec31883529c1b117c23c4d1f854a089268ecd1f1a39382e287840c9c13178c33a4e0781d2041a702c58d0091380e0ac84a09a3f14a468f4e018b5616da2c6c58d0be10d1601583449bfb17fc6fe84529bff0dbc1534409881212b26fec6430cb10d160f884190612083a1a1c34306da0d126dec0471b7937ee17b83409bf30c2c107465183f21942119c43b066a08ca2c7c6430b1d1676339859c847307ec11c423d808a08f26d5c0471b5537de1d083209487290c56c81c91479290e0df81b90376290a079c0e7006603ca07dc42b01f5178634b81990bde17826fac18f0d22175e33b85d69be70be426d466d8cf619b202ac055010d37c600d840c887b10f4118c1f304611a0e074844b0819163633d858c8bf737b430a458b8bf619e42c5467f8d06188e33b86228b0719fc2c1864707ad37be0de81ec841b07c41064ded8cf217ea29dc52d0a7537ae0f8841104b608326f4c281070a0a726f3c3c9019901ce1e581eb0abd01be037801100e537961ce82130551378e05781e100fa03226f0c45d05b613326efc4f909e210326eec1c908ee14fa6edc64b0c9a17aa6ecc383069a0f4a6ebc531073e13d42a64dd5815a0f5c18680ba8a970e8c2a544d38a6215242a584d3084210326e9c5330a1e15741b684da9ba30f642aa8dcf8d1619126e6c1e90ac10c6e20e822086330c6418d837e9b970f3c06f4dc9873a0ab26e3c1cf01f51586299856097c307e407380370045168633d85a097bf2f845ef837e8ccb10ac01b82248bef190c2fb46358cca18d211dc1fb047537060fd823c9b7b07ec6e045b59b7a16d26e2c49902cd370e1618d7b8b0a16ea308cd7b0c21042629981090896113c2b04dc188a208f26dfc0e9021136f634686449b7704a40b34db9873a0c7a120c1fb048136de1c383d89b6b07ec22882409b6703a422881089b6315ac2b18b3e8cbb17cc2cbc6730b2d1836346860c8b4719942d145d18ce619722c4c5890ba136be298854a9b5b19ec2f84dab88a2041a6d4c6450c571a343154da78b56191a2c2c5850c21369632283d89b4735dc3234d9d9b3a281a6d0c34f0be219ec3184d9f8b9619dc2d64d9d819e25fa2adc5330ab5366e2f8867b0cad366605980b7010d365e2e586770d05365609481629b27161c3434d9180ae11bc6c64d8f81d603b40da4d8d825205326c5c531039e12542a64d7d8a5a35f26c4cd7f03d9361e2f385ab8d0216aa2e4c6810b9136160fe81ff06fd360e26e83209b0302b41ca80ba9aff35dc2f34d7d872a14f2328c427044d17b62c485ec8af315e432883f49af719ac3494d7985ee0c826bbc6810cfd35d62f28d738d1a16d26b8c6950b7b19342de468b8d1a1a2a6b7c057029916c6345868d0bc9161e2c385b09adb02b41c481bd01750f7605783b303ae031a1edc289054d0d561ee835507b535ae23681b106fd) (ReplayFast.packedGroup 6 0x6bc18282010ede04645ce841d888a1074083840d0a4e136a182cb77027a2dcc0d081b1029a04ec0d4840502ce2e94012837d015602c41b580b3055e2e3420a8e0f0532197c3308931137e16642fb85c5042205ce1c7807502a2017c0b98a61009e075c0de83bd019216dc2d58601060a02ea3b7cb8d006e2e12202c4050ede1dda3bdc3b31d191dde5c28bf3023a36fc2228bfc8edf10145f98117023236fc2228b9c8e7302245ef4405880a2e94088811d183a31fc355c4451b7d10161b5837d016e02d45f082af034206c40a6840516ee04445de8dbf088a04745e24405816e02cc09e8405053228e4355808902ad1aae51c8373035236fc227856114d6127c5304405971a04446048dbf088a0ff608e8c34827706840d8814d07fa1dec0d081b1029a02d40d480b702762f243bb840502ce058c074802303f21ce43be808b0d551ce65ff8117174110165e480b5016e1dbc39c8c8902b230640748023080a36fa39cc76f016e02cc04480b5016e055c074802303f21ce25e4cc391d522f2209dc77b034206c40a6837d016a06a41b580b7055e07e401180e902c62f0c0ab876f187204ec5e44c39827204f45ff41579872056c0ab8c1c98730df41b9836b06f22f440ac8bde978702dc059808882772ef45db8bbb02ae04ec3b743fd816a02dc1fe477b98ca06840d8814d016a02dc3bd813b027a2eec1fec0f701ce0ff4011477b834206c40a68c3918ca3abc1b5837d055e1dec6cc877701161df23bcc1d703d91dde05a80b70eee1de4011477d8efa0a5c1498bbe8efb2f0c14c8c2c8ef706c405a81a9016e02cc0b0876f0e72008c3bd87371d621dda39cc0b30efa1de439c8eb180fa2f5414c8bb69d5f06840d8814d187202d405b8be117e72fcc085811717112fce5f9811117093ab6756811902262fca756cbfd02163052755c08b1b3131960d081b1029a30e405a80b71832319401180e71d5531960d081b1029a30e460c8c651d57042c5ff4c6587fa03da61cc37d016a0dac05b80e9004607e41fe82af1d562f2461c80f717fd30e60fc8c3902721de414a8c65023212dc63d4eab86d60df40fc82af1d5604ec3bc8ead1d5e04645e24eaf86d60df40fc82af02761de47568bbf052612dc5e14ead83f20a6414b8c2d03f212e46204eab87fa07e4755813d0ef20a6407b8bf69d5703dc5dd476f816a02dc3b7876d00453aa609d8bba9d4f017405e448788fa121c2064ea58846108418e4ea3870e3a866c4853e9ccb15bc7324e9f8ade07441d38e831b5e13b474b45e98bae17a274ec53708d711ac1bf421785b6085c13f43db85b6122c1d182f704263a4418e83db1bbd3a6e1d8852f015a0e243004e9983f207f41534e97890a11ec2064e9589160aba749cda707b13a4622b823504e93a3e1ba836f06813a360648e8b8b6a0f5a744c3b10766281a743c25d04b6337a742cd49198a09a46a84e8383a2151a740c3a71cc939fe0f481698a2a0f1c2ae416582d2069c0b24e33850238ca73ec48b054d39ee17786189cf315b473bc4ab1ce539d62f683609ce707a42a44e7186ca0d02737c1e5077e1552736c1c7017e139c2d9868901e1371603a8dc49cd7109407a4e698a5e14b45a84e67885210942a640f188ee0e440784e6583a236ba31cc3910c71365e2738d9688ff122423f840c9cc707642a94e61838a139c29e4e4d839e393272fc22b0679397609481e902cd396e1b782ac9cb3180c3434e5786420dd415645e38bc60a6a72ac2810535365e0e28d970a79394e2eb85b89c9b0e6c7264e51884e0892082c44b02090b1e33e860d058d393e34585548c5316cc3144e4d8ae6391a065c3bd00fa032a725c147084a03e2724c2f7067d391e2468dae9c8b1a1c31383d29c8701940a64e419af60b1a2f0c52f0a0e05d42f04e3f83ca154c6b880c8853f36bc237829e9c7b127c2aa4e3b877a029c1168dc30195365e6cb81848c23155430882c69c73180c34a45e18bc2155a71bc5070aa502fe0e0838b00ba027c05f4e35888a0412719c29f0c1216ba2f1c5e30d0d0a2e145837e8d0b11dc31c805d0d0a182414f4e31883e03d230fc61f062d38be0228dcc841f0c3c107461b8b0a186a2d1c0430b4538a62158e289c5b00cc0474e2b885600dc1144e29806e089a713c41d04e6053e01a814e9c4b182430d423d888608f2138c28908d908f6138823c9c4710e401d8027056a38862c582309c3f107c07c458b8b16012270ec59300bd382621480f89bfb0d8c1a04df987ee37026f9c065055537ae20f80f69bd30adc4794de7888a381a6eec42b01f10ac60d3814c85570aac1b382b09a0700c4681467b891e131a2d1c15f0b4519e633c832f0cf5375601782950c9935ae1eb8d258c02191a326c2d70c2e18546d68ded0c99347e01f8dab02b6347a68dc12d081934066fe82308cab19546804d059b36114a32ec415009600bc09e805f0cba0832681c30b04152fee1cd823e881f103c2294bf988920902346c6190b510d4e1a985ee8c870e5c18f45fb8bf60b5a20cc02f0c85083e20c820e8b3b167403f4681883a089233dc3351a4919e6681832d1a0919de54880a7155d0fae1f5820c8b3b16742bd4673873a19ae18f83750551195619783311a3503361e580cc8ca72fe45fd837e8c9b08341f582308c9710cc1184643852a37aa320c4230449)) (q (ReplayFast.packedGroup 6 0x44c5ce4139804a00bc5c880470362003c0d0815f083604e407c8146801b0034050415f804a00bc5c880470362003c0d0813b829a04e66f58bf280730ae444b402f973208ac03a837306f22e0c19f832f005e2e540478de8805f2e0c197837306f208ac19f8b7703620684059802f02b62e94259814d174204f44e2807d14d900be5c1837306f208ac19f8075036206a4017816700720cbc5bb81b1034205345d0813d110a12dc1738b9d04a6297201cc1b100ea06a42598166805f2e0c197837306f208ac19f802f174a0afc55c402f97060cbc1b9837904560cfc44d84b7173a094c1738aae8053145419e4007852a001a013c8d71096017443e402582e604ec01c820b004e009425d8c68804f0d1c0148027027605cc01c820b004a00bc1198279052a2f040af813884f3309c15a84af187908ce1a38029005e05cc09d8039041600941be80b506e60dac1bc80b717c212bc13c82b5022e300209cc233178100a605a80b700522f84202402f868e00e40178bc104a205cc012813b041604e421c83fc827300ec710402f827605cc01c820b004e0a540178347184e094401284af082d00be1a38173027600e41058025036202d40d080b717c2051c05b80b517c20df41b9836b06f20fac3298139060a00ba1f5c4bb016e02d45f08251005e04e4602402f88ba296a003c245005e0b5c6ea8617000e165402f4027804e0d1e01c813b02e60d1c105402780720df405a837306d60de405b802704a209746138be104f3045c329402782e6009409d8039041602d405b8027178200ec08b8bbb17c210145df84af0c9a08ce15a8bca82bf0adc0af8bb6804f045c013803906fa0dcc1b5837904f2194c01d858b046509e60b9813b0072082c13c81111bce303213cc0270076162c0b9813b0072082c012803b016e02d45f0802704f2379c20e804104620fac604441d856a0adc257837d03620dcc0d4836b06f202dc05981630e71105e7118c3c84f300ec702423386fa0dcc1b583790ca600ec5f9810717da08cc601420b978a2e746308c4f082e00ec128802706fa02d4058836b016e045c5fe8be1055209e461a898117d22b7404f80490b1a082a20bc0b5016e0a5461a8be1083900e61938038868f0094156c4bb176100e601c8b8902e62e545bb82ad004a0df40d880b503520dac1bc80b717e62f841548b8d16fe0c7c5cc8295061612bc0b18ba502b22ad201cc173016a02dc0888bf3177a303c5f08027068e30245f28c13052a340c2fc859117de00e402443fd895e2f2a1a3cc0f04ba3022156c13b0b8a2e720b9c3470276105c5ce837306f20444156817318290d1e09d8417068e06c40d48c4f07fa04ec20b8b9d068e31fc5e280b7016631bc12a81af01122f6220bc4bd00491016013802b177d0ff67558166868f12cc01240298052009c5dd42ad8222041c60a421b8dbe0d2436c413b843604ec1568b9504ca2e62156c26b04d2317210dc11d04360092139c05d10e904ee08e813a847b05b443e421b897e2ec209dc13b173106be02582bf1a3d04ee05a80b7027604745c68be102322e1209dc11d0822044c5c4813b0bde2dfa09dc107175a10c468240e188ca1a0a055c1f903f609ea012c025174200940d081b1029a02ac08e8c7a8157045c7188bfe804b04ec05581af16ee08f401282990ede12dc1564025835e02ac09d81a1036205345bb823d043637345c88b99027a0094139876f16fe03842e08597068e3aac5bd43478096017a139c37d06d6080412382af14b1086e09d80ab035e2ddc11e837d06d609cc1008299055e086a139c76f171a09cc156c1191739086e121813b015606bc0d081b1029a2ddc11e813d1d562dec108821a847b2e6409e81a1036205341be836b055a2e5414b887f011e0d1c10d8201047a09fa10dc0b112622e345bf821b14c6027c51f434794b238bc1268b90847b12d45d840e1882e04f4070811902fe2e742938ba8835f08f408e81a10362053408b81ae82bf02dc059808902be04445de423d815604ec0d081b1029a08f41a383fd080a04745ec8bc302be17160888c14880b04742028c35006e107608b8bfc880b092c10843fd87fa047462743fd86fa0dac2248dc1048609b415783fd1d5604f45ea829905ce21fa1fec21107f90d1e11e8405083a0df41b582ad047a04f4055813b034206c40a6887f011e0d1c09e85f714b2171413f45f7848609a47178c4e8b8b00dc05b80b30112057c756441d86fa0dac156823d027a06840d8814d045610141a3825104fa2962202c297068f0474630423d822e08f2182c305188e099c625430584a2095462e423d815608f40d081b1029a38c211ec4b51809084614c865c815706840d8814d060a045c08e81af015630047188c7e835f2eec7188bc481570dac1be813b06e60de431d81b1035210140b18305022e04740d782af02ce00940d0814d027a0d1c20e80ab05321df411e8c26815711141b983790156309c0838173868236d2055c13d016626fc058893101561054707865f0cc216642fb85c5042208340b982431b822dd220ecc35053221fc04584c6868f0d1c61a84151c1e0a64125865f0bee08321a3c13d020e38c41b9822b06f20d1c5fb8bed18060a6419a8a64835f004c00a81af06f200dc20e8bfc860b06c40d4840502c60dac1b9837d06f218ec09d8013002a) (q (ReplayFast.packedGroup 6 0x16da753c1dd03ca2c326c0c121038215f2034c48f00d11026201840887d7073c1f545e982ea074c6ea85e9031905fe0bf8d809b37070c6cd8de69d4714546fd44d988de052a076c4d905fe03b2750c1cf092a31a41514e95891a31a42a2418382ea060a68dc1d91a353a0e71e8554978735cc3458bc29ccb0edc1dd8b5e9a070edc6814e6189ea0a8a70bce171af9395e27e83429ca7379c6c983449c7f003c1144e3d83962fa21bcc39f06f1366e04f8d9a9c7719f42d481c31b0205f46be4a39891608fa09bc1370bb500560fc81fd002a28e2248c3a3092238de279823e9c47110c2064e2189ea08fa70bc4dd1af138466d98a6e9c1f077c2838df50b89382e04b809b0b0137c60218d8c83630b6c0d84de99a3e0dd46f2417f82fe35f26f3c1c3071e027c05d4d97872a027c6cb4ddd8bce37560e981ec9ba3072c1ca85ab1aee37425e1c1e517852b760ee8adc9ba30ff46c8853e9b8f176c08f814c9b8b00dc6ee4db58b5a172c0c0418f814e0ee40c78e53018d367e2e585b89b37367c0c244f789ee1032634c14d029200cc704406d803e004c036402198d2179200ac021002a01aa6ccc3bf03ca031a105c1e504150c961ce82af06ea0c926c7c23504f914ee15c8554826b04d429d4d7f893201d40b24d7585ee347e1098db89a372fa42aa40559ae2154a021c16702c6010c02a4d038a0e155a65dc2f7073a084c18e4c898d1630e429781dd015e35cc345820b030e01d464485da99671a2c7374c89823e059a0c3c1df077e17dc0c380c68897059c0b0844b1c0d31fe3028621053a0d741884c7b8b7a0662637c1370af931a634585f698cb35fc6be4c61894e156a627c363063d312e1bb8369063d12a624684a8988f361c0f646118776184261ec2291c5600d40a34c39893239ba61ac1cb1b01309e093857a983f337c08c8cb29833079460c4c1d9976044c66f458780ae161a5e0c1cb072a2f02606cc0d19752f661dc81e50b8a029c5ec45878b0e0ff260cc12902c2365403a84991832082a082c1051c2e156a60ccd711cdd3056186853c98270e4414b853e981f385c6c58342981b32cc0878cde87970e7472b4109879607ac0844bef97de2c2a604c1bf0a7930162b7876e9807126433d4c0188ba09f2066c48f029501ce03984a301992ffe0678a2e97fb36142694bf79752113c0b1454b8916152a5f7c0ff15892fb61dd8e3c97d32dfc34b4be5864e0d0a5f0c23706852f666b880c697ab0d941ba82ae97a3079c6e34bcb825207a4255837d1752113c6ca4bc9895601ca5e2c1d91b112f0e7378dc504152f0629f8d9307f92efe1b18e5a977b12642634bbb89ba2ede17b8df6976307840644ba5873a2e220d8c213055504260848043016d06b60d6819f03622e925d6c391072a264a2d3c5150b4d2abe1ce8213155e0c725d4c163173a059a5d2cd8f1a3606d25d0c1d703a627d25cac1d517292e760218e06973311742b484ca972b074c54a4b9183f207ec13a40c5814e03125c6c03504512e2610982a6970b0f2c0f5856084e304ac1384b8383a636225bfc5ed03d92dee6be8b7789ba0c8a5bac1d701910e961d28b7480d30734034814c96eb073403480c096e704ac2364add814e2ad61dc80c6955f0dd41534aad84260c8a254c1290291129625284a9081929ae0ee8e3a94cb14bc6e84a63837e3a8a1a9c25f06a528fe17b831e94730e8c74a49c5877e38fa2eec1f70bb9177e0fb85de85eb07dc17a412781c6049a143c1f5050d170e0fa85c28cc3071c33045f7877e17da2e2c1df0b890ff60e583fc8efb0e9c73240f5885203d21a2c38d1cc1083e1308344806300c410740f1839203c23bbc2bf0872056c708476f874e3a0a0bdc04702f503ee01b80fa8e731a2c36fc3bf0bee13f41a0466187263a9a32ec6650be2051a329c3bf0cfa35cc34580c90bf3056c73745f783ca154a2e2c3b71c6d17061cc82df07d1165e1d883d68b2b0eb41c483d68b1b12ac2c5c56900e50036025802d001910761eb84199b9e154a20bc3cb03d61572202c28107160d821fec39501790fae24a854a86fb07a4255855a868f144c70540cd83d60f2c039855d094e382a05bc1eb019902d605a80b7068d0de627a854686d70dac6258c4704b2309a1b5c36b18620934616436b848e091462e401d803a37c21a3c0e70066008a182c26d05421992156c033084a050c07b427990ee0174454420b877e032201cc4531b361062017c039004a010c105802e84670e540e5853e841704ec25d8111183d057e6ba81ec807300e4012800f0362057c0d48167097a02c41b58379016608cc06f82e305be082a119c039004a003c0d8815f0352059c25e836b06f20b84173820b805e190418f811d17b231fc61a8be918de056c1858261155905ce1ca853e8073057c1b9846f036202c40d480b302ce00e470b808f0ac205cc1058891108621740b881bd03ae21d4247848d112a227c1c98ea084170df41b9836b06f202cc0b7886311aa01f424f8bde82e7225c0abc16f119500e60d8815f0352059c017808f0222055c5e88c1d0072303a0afc15f096212cc058837306d602cc1f4808f01bd057e01284af008600bc09dc111023a3052017c025001e06c40d0802f16f6010c0af813b055a057e012802f16f6010c09cc15f171100be012802f1722011c5c4813902bf) (ReplayFast.packedGroup 6 0xe464340078082053c003803b19160ab45e681ab190200e62198411007106ae25d8c908077001c020814f082a0a4c5d3803b005638141064159856e0c22003c1af046201040ac81ab00820ad415681af046214dc2988425092e04bc0038371052a04745bc4371856a06bc118822b029e0c2613a8b44800f001c5e341ab835e08c402084c702b30ad40a785370a6a039c20f81590c9610320acc2b5088a107c0a78537036614d40d580e708ae0dc414982950612306c0b18159155501061bd8c37008230ec25d8c44808306bc6178439187e0ad42fe837b186e053c21686670bfe01046058445173910e62fe85a3181604445c7442d86f630dc20f81af0462053c29b853501ce0dc421c842d087e111461f8c0b08be380a21cc5370a6a14c4206801d102a11c462284b5187e10e4250815102b21aac6054371968a1fe41b845fd86f630dc20f81af185e053c5eb82b70cc618d42fe46638a6e14d40208dab181630fc341864b88ba1fa231ac6630eee30fc25a8c448beb00fc15b864a86e3115c206436988ba09d2184c2ad09762f3a107c45d172106be29a853106ee06bc1b88c37173e0da40a78c830612083c2fa86351e7a2fc21b8c37106f704745c743718a6a14c41b883778852312c27d4371886610440a7811d17562e04018cd0500610da60d78c71023a2e6a108cbdd187600fc2088d00835f11747a481af0982084422282bf8222308a108c41f029e14dc29a80e70d9610320d7c08b011a12dc0d581b302ce053c0d78bcd1772056c15f8aaa835f12dc0d581b302ce3d240a7837b03460dc41b48377097a05346f5800f0d5606bc5ef8c3f0422322a0d7c1af02222f4a118c37b06d20aa415682a6829f053c6e28230885710ac7118c4d048a317a711c259048e3122215cc2b185e0934619414f829e388c70c811d186e3864073842b171a0c160888c16829f388c5c782431c322e7c7a88b9701f610ac0d981a3060a053c0a64f4f82262e2a711ce2304be098c5cd4e239c323d3c5cf4e1981ce107c7114451859a11440238e18971b14dc29a81fb17193c961c38f249ea309945cd4f4f84c231c27a6c3e718bd3d2e2608c5a9e9313045da4e238a6e14d40fd8e22846308c45cd8c4d049630ca118c231171e09546154231848e09845c9420988260c241498208800309141498415046200041064f478bce17ac7a2c5ab1aee189c7a0c63d1af93cfe79f8f41199d3d0e1a58d629e773cec6ab8d4304b2356a7a0cd4304c2356a79fcf3f19b6092c6a74f3f848e09546624f3b9e76353c1228d629e7708ac1268f3a9e7b0cbc1a74f3b9a92091c6ab4f39869216525f4cbe91cc53c061d88f011cc50c761ba836706393cde1e08e489e6b0db41f4441987621062799c39d06393cc6101834d1a9d3cbe6d383d49e5b15c43b74f2b872e35e2794c39507a6368c6be4f27986a38040634f2587623c8e0df8f2183b23be61ec8b7f96fe193a779c3891de63be41c188511e3f122c78a4f1d8ac6122c7104f1b83d2156a78cc0ef195d3c5e22182389e2b15bc7104f1380fa390277ac1c301753ad60de8ef49ccb073c75a40c583ba03125f6c3b11cc92eb61c38bac8bc3078c5f641df83be1782326c2450c992a3e0ef8a8e988f06f4623465383aa194a727c3b11c9e0f5a54cc1d903aa074c54c425b9982096c66b4f11839214f2787c1c701793c3631c892c9deb071c77a4f0b9e161fb41a487ea8f671fb43d987f717b21d1a038c017001e01c2785c34b069a2072623cc4701793c261d883b310e5364e6c986389e0f075c6f74edd9dba21725c6c45108190a961528b8c9e0b3bac124ccc10492335a773cee719ae044c65c4f0386ea0d9c1904f019d9a1a5220cc41907b1393e72786449dff0ec47314efd82e2222a65bc10b022e32da776c0e71dd93bee0ec8a649df30e1c1c488569def0e1c1c4898a9deb072c52a4ef387120e144264ef184c63512113c035044d3bbe0de80bc9dd73bac6a5824b1ab13bb60758148849309246644eeb84ae098c69f4ee9870e0e0c4124ee7822204746994ee587120e141c189909dc70e141c187fc883b0ec420e4d11890a122c1144cb19a2232e40858cb09a23045c0888d109dc33b443bc4edf93f626ec33089169dbb223c56e889a9db70e1c1c48385132906960d2843c9db30e1c1c288ec9daf05bc44949a7870e0e241c189a695fb2bf456e8b3c9dab16ac3304ed39aa6358412b8cd08847108c1104b8d88462e32764cec51d913b460de81bb037e24ea745c3b31d16031a761c3ad07ad34866908ec3021e046c65c4ec3996204546884d219a42335c0868d329d7f3b0c75f4ecf870e0e145924ecd8c4e0f6275fcebf11213b2e42e816f10c53b264e8816b13753b1e1d981d70b6b0f642da80c8831b074c0c64ec582de05c44da4e8d8766075c7464ec382de05c443a4ec1875a0cda75fc16b10f53af66f38e0115b913de27784f69c430e7c7104e6b83b2075c51840f381f639ac07982aa89b3027c6da8de682e7072c2d58d7707fa05cc02b84d89d7705d46c04a3f874228fa75cc3a1063d3ade008800f010d3ad624984f30a8939ce1e38e72831f05d40ee818e9d6702b405789209d630e7c18e4e0f814e383a681c1df1a053abe1e48dfa9b3705d46cd4ead8372061231dce9d0c753aae0df853e82a7054c0c54ea99b02)))) (q (q (ReplayFast.packedGroup 6 0x1fe334859f00fd00e60fc81fb041a091401c84c11e7d0916775825504d609846a0420d80720924260820d048909260fc81fb1e7d08360fd81f9041a08c612382531985053e27a8230807300e40a7424583f607e4124423183f207fc7584029878e00a2106ccbd03df097c665414f83f607e40a78cc119920914668414f83f607e414981fb03f235141258d5280831d946d98796807f00fc0a7804103f607e410681ef06d60b341f382af048e315a106c04103f607e421582cd07ce0ab41238c5a83df07ec0fe81f903fe083479d83e307be0dfa020c1fb03fa07e40ff8041059a3cec1f283e108560dac1bf4039807207ec0fc8298829f053c01f81fb03f207bc1188299853232f41268cbe853309641238cc6846333440fd8231048a3322118c1f9198107be0a7803f03f607e411881ef0c8e00e41aa829384ba094469f403984c200e20f7c1cb03f216ac6bb81ef07fa08cc02b846f05561b3c069874d0f8a0ecc3bc8f47052508c60a781cb03f21b8c069875f0fb61de42f385ab1aee0ff4119846f03de015c155880483df00fc0fc81af053200e46a2414f839607e40f7823110421b8c069875f0fb6053c15bc5e70ef10a566c98660846307bc16681f9052a0adc11886470b5635dc1fe8d7d0466015c26e846f064a1b62118c03f072a0d541ec834b07560ec4118881d005220a215bc295007e090c175429583de0b340e5839503f2034c14a83af07b2191c32785ed056e1de40a787d0856f07e40a78754856b038c072857c852b072c1ca87510f960ecc0eb8ef883df394c3d082cd007e0a541a683550c8e16ac61a8d771afa0c1c04c86451ca60e54056852d075e186414082850d6e0b341aa86471aee08cc2d583fd186a00b41ca80d3027a07bc02f85930e7e1a643ce857700f63a3214ace530f5906ae1ca85e3046500fe01f81ab052a0aa614886e2852b00fc14a81fb03f20b9413b429585520a52157cc5d07ce31d2156cf4d18f10aa672986b6852b1b640acc15903561b8c01f829183f607e41738276846307e40ff8db8805307ec0ff8028835708c41ca8295052206ac01f81f90c8e16ac6bb83fd0466015c23782db05550a4614882a90c8e0a662d58d7707fa0a6411942a984620e5414ac3d907560a520d5c231072a06ac1ec83ab055106ae14881f90c8e06ac14942a983f607fc1ec83ad07622004014880a85230aa41188041007e0e540fc8291055e053c32382b505590abe15782a9056e00fa15ac29507b10abe154803f05b60c0c148823100820e5405c853903f20ea415a829507b2191c2d58d77186a35f41868c3318623612148c2a904620e54056852d03fa07e41b183ab056a0f6432286470b5635dc61a83fd1afa08cc02b846f055e0afc183830d0c320a443fc81fb03f2353c69f82bb0972353215fc1f9075608c41ca82b507b2191c01f814f05520ade17386d8856b0aa41188041007e0ab617386e28553083c01f429583f607fc1d683af0762203c01488188527053c3fe404185260f9c1f18040852707e46a48c2f185a0832118c209007d08460ec81ec841b0f841f28d8484130b3410741af839616ac6bb8c1307f9053e6bb8b7a829b0f2419f403f8d96068c3f78395007e05341ec83b301a61d1a0a6c1f90c8e35dc6be84dd0646053c3f5403f83461fbc1ca81fb03fe0b340d7868f0c8e1fa41d782d107ae1f9c0a6803f06c60cf406985150e8e1b7c3fb41af859a072c0fc85ab1aee0ff41198057182611bc15587e6835716ac6bb8c35061e35f20d1c0dd0d9505660fc81ff0c85053e729879e829b07f40fc8e99055211bc023c057178101060fc8c41188a0f7c6c2403f83f207fc6dc8f0a807307ec0fc826704aa34f2018c01d1c0d00ae17b8c4f1c91001e18f8e51064100066e280008007072c6c48232800300040038e1908a2000a003c0310002386408e830480030004015800718a100ae0188001185600ac001814f007e314c20a8293041a17cc2e88e31025e38340208c54806300040188038808312d462d403f8002386425d8c5a8073000401c8b92807710bc229403981ce00e45cf8ba3084a2e347a74039807207ec001814f0a6e14d40738b9f174e2e3c224840d08522eac01d840f0cae36b41048b9a80772e7c21a843117162ebc0238106807311bc24c8003059a131a001c001000e000c5cf80319c322e4a001c007000600040188c5100023d2a018c0071c3204441938c16800f001c08e8113064e2e2a003c001023a2e4a001c0011892000c1938c1080070004624800318ce30bc70c8c63086a10440a7803117cd000e29a853106ed000600081af0006318c08e8b96800700040d7852918d90006020814f000e000c25784b500720a4c0008be30b460afc5da4039896a323a001c04100060a4c14a803918fa0ab45e34039800e0104001829500720ab42588bce8073001c0208003029a10cc149814f02b20adc1084003800e06bc118814f0072000c1568bc7007605345dc4003800e01040a781a318fa00045ed85a3182e04445cf4001882a00fc15b82d70c9a185c30a80030cb636b46f6859b000201fc1f7816b08f1068e003814f029a056415b85fb0be9056608e8b7c829b168c089811d171500ee1158158807300ec02081af0462053c02b81b303460534115803918fa04f413a8a5880770104003814f0962) (q (ReplayFast.packedGroup 6 0x1b0435c81751b2e1b542fd85e51ae62b7436d85f5878217d22fdc1c50ef117d61cb82f71af2147c1a0459f82de1ab227bc1731bb9125e06a86a080db0b8c24b406b83ae07643b3401f82ea365a009c0d90ae20374009859f09ed004e009801f00d60fac036459f81d6039c0b8859f0d4d17ce0b886a68b3f073c0a345618736170416f848b1cb513de06e86c089a719e432a8d16894b13d46bc4407878e3a8a00dc407003637041a1448787660efc1de8b6288ff144c28781fb1e290d9e23d83670a920d8c1b78daf033e11b21b3c19b034e36bc1b3846c88a3146c1bb416789561582070c16701c2058221cc2311979057e0af80c6886b14b41c6860086bb0a741ae831288670c542d44429875a086a206c51b0a3205321edc3890b2d01fe03f84a086d306f41b48534879b35dc70b43a9885e0a6a1bbc3c70ab10dae27a8f2a868f35dc6c1853c862b35cc6d9430587860e6c2ae82ad0a910afe7898db2855f0e3c04f8314855b111c6d78465029d0aa6232844902990a4615580fb195d08a61bc8f15033a066c6e9855b094e07ea10dc38307ad003661a800d07f9083e01a82a50452109c2a64015802a13da0d6c015035901ce00a8072841b00541a340e1802a0382104c01508fd07fe00a84a483fb005474f41fb802a3a5a0fcc01507b5068e00a848682b300546ef414f802a134a0a6c0150819008e00a8022816b0f1c28a855880830e1c1d88450807f042c08b8b8a804b005405a80248073379c4e1401583460aa40208014805317846b88db2802b068c154801502b200a43228039029a0e2401f414d8072068c154814f029a3b8c77482db03f9053615781f903fe3ae40a6414f807200a432281a3055200540ac803f84120f6201cc0290c8a00e40d182a9041a00540ac803f0e1e0ddc3f5838307b20afc16682ad086a07f43f9403f8052191401c81a3055200540ac8389007e0f643f986cb075210d2014c039041a00a40d182a9002a07ec3458eff09fa0d0c3d981a3029e02e400a829101bd053e0fd820d03460aa4014868b1dfe13f41a18015029e0abc14883cd0dd20dac06f414f83f608340d182a900521a2c77f84fd1ae6053c1ee834303b200540ac80c9015e155401c852f0fda1c3c198833306ee1fac1c18d6b057a1fa20a7c039002a1d1c107814f060a1bd2107c20d03460aa4014868b1dfe13f40fd8342829f068c1548015055e1d940a78755041a00a43ac83490b4500a637782910851005621c80cf00520054157814d829e1cba00ac015007e10cc0a6882e802b00a41e780150072083401f821b075a0e2421987f30a6a083c2f582cd1d9910ce0a780288437053c41e402981a60354154814d0436033c069869f019e034c06a8433055200a42cf820c886710cc15445d18c46181a2d1c3890b3f165c2cdcddb0a69005600a82a88b073a340ad8e4e8a6f0f0c2ac4535837a084225dc063028d12e61738496896b3034086811b1a7112c65e18da4892f117426544518b0614fa21fccb7195d10e60d182a8886b10d43fc82d50fd110d616882d30fcd10ce02086ee885300e43fb44159a52044c68a440f80ae023a1eace871d090cde7498660827b071c09e80bc82b30ec41d9876a81573cbc6f3402987120e0c38e4015805215a406780ab00720abc3f9814f002a0562020c041082905660ac870e808301040a7829100523c2c06b80410752103c0fd81f9066e1c5c38787230e3a1c4c1d782d3045a0bbc140820307aa30a46128d24866f035c148802900820ea401c81599e16103c3f687e90fd61f9c1d682d107aa191c2d58de70f3d0106014829101ae0564785804082b300e40ac404180520a4406b8569134e10a44178815104a1fcc1d6822d05de0b4c1ea86451ae618ac19b84fd082e0df4020442980520a4406b856908660b840fd8429007e1c3c39182d3045a355a219c0290522035c2b481fb03f210a401f870f0e461c74389822d0406350a218c3d5085f1824324442d845a0b021bdc1e906f500561d483eb002910ae16883d888531c5c01f8814884b07ac0b4441f89163a020acc70f02b21fca20ac03901561b2a207c389070a1c4a1f7c48d0ef90f96245877c829b07ec0ff814c87c7073c246854487c3073c72343a985c207f61d181fc862b379c314831481571174055437b8956059a1bbc1f903fe3ae21b8c1d101810aa601c82a90fdd0dae29880b1074e36121b4cd8701750c9622e84cc8613369c1aa42bb83b21072157c20d055e00e43cf82910d6d0abe1578309037e00fc15d8dd50e090abe0d1803903f207fc3f7803f055a1c3c75c8387055e1fac187c6471aee0d12184c2bb037e1de4182c0cf05221a9215dc1a303f207fc2f38d7705760c143d68eb9068a2082182c2bb0bd6189c2f38d77055a07fc1c38c0909ba37dc15f83ad103a0d143d342bf87ae0afc1ec42bb8bd6189c156803f034600e40fd81f90e1e1ca43918387075a0aec1ec42bf84123c2a15dc2cd06d10abe3f68f0b1d850ab601f82ad0e0a035c35e42ad805200fc15782ad0e6a035c37742af807e068c39480d70dc50ab61d881bf03f637542f282998d16395c731429389fa3bfa13acdcf07a5083601c87bf03f607e422e827505ce1b120d1c20d08ba068a0fec1fd03f239f2124c39b0786159c1f4420d841a068e01c81a2841b07ec0fc82e304e9) (ReplayFast.packedGroup 6 0x7dc0fa83911cea1b2a2b3c52f03ee07d41db8e390b8914de06e86a2863b01f436f40cd81ba0332180c57307d1011e109853709ba2abc18e846f008e3792066c0cd01aa1a8a172c4dd0a7e11bc55742d987761d3a066c62d03e607d435a82490ace0b3416c82e50d9a1b4c1de86070d5e07a418080cd093207440e782c10d3a1aa476a860e8dbf07cc0fa83bd1b86032235ac6b50db7037437646b58c5a15cc36d86b505b20b9436646b581ba18b41cd83e906de1b6c1df852f015e07dc0fa86cd0a96122c0e88ba50d3a1ad436b8de7071e1a3236dc62d077e14bc05786d983ee07d406e8e4d0d521b3c36ac3930d1a1982368ce2505391b2e0df87788c5b1b4436580d901ba19ac31681bf0a5a02bc0fb81f5056f180415b46cb877a1b2a368c0dd0dcd1b3e06e80d90d391b2e06e86d28d83379c35a466b81ba1b0a316c3950d390ce60fb81f3014e0ce431685bf15b9184e06b86ec8c0f0ef403e81f303ea0b3416186130b7e36ca2fcc8ed05a223da2f9cb6916e226c47298aee8be335cc34585f88b0f04a463445618aca3a022a1c1f503ee180222bc2131d72062417c814f08ae09fa29bc39d1afa1a1c2c3866a8a53117416d827e85430a84211449787620ecc514447f893e299221ec48d099110362b585368027004c21e4375802611fa156c0130be108a600982288553004c154420d80261032104c0130559033600980cc802b004c00a4073802601ca0efc01303bd07fe009820c83fb004c10441fb802607fa0fcc01303f9068e00981fa82b3004c0fc414f8026068a0a6c01302b103a6009814e81cf004c0a640238026008a042c19d0a86136a00dc46f1779004e07380130d9604bc0b5879901d21e340778607010a1f843a183750a4a14842b784970f621f7427381750f9a383c3e98bb70e120a543e08aad00350dd629480e6831315841ba8d1e82330e8c51c40e98be61b02073c6cb0f620464009852301d2039c3cc80ef1a5a34540c48d068d9705c400944b582e6191a049c0930bb90dce0d483730a910f5674283d51aca098c66a4415896a105235ec3c109f51ae607f8cf88d570e1c7228344860307a4180433f85ee0c9c19f44658996119426645718ae22fea353c091007a15da2cec03d0096167231fc63f07d110f61cf84f50ade3c54242847b0a8e14ac0ce8455087a0532350c39105020d822fec1d907623a0a155cdc5055511fe2b1847f045313d411445e9837217a22b0c39d0bf901b62ba806c894b15cc2b0423184aa08c21b3c56506cd120e1cf84a482cf07a40b341ad834e06b2138c48304e100060008bf48d3700045c341df8a622ff20bfc1c302fd06ce1db81de835b06cc0d640738ad201ca2f8c3c7081a15722cfc2d306a912ee27a8bb68953158c1bc43ff89ea30121e8c1d1060b15942a5414589ea07446eb8aad064617c41b84069825201a2075cb7f07ad03362b3830480d7073c24a8e4280c70194066401380d61a9c0318eed039e0734075878d0d82004c0ed87b08027039c0a58eed039a1c240e787dd00ca1f041ca80130fae05cc323868f095203a407382e708ba131c266843f1dce12642b483d10aaa1f82075c16f07fe039c0a2406380d61a9c03180eb01ce12342cf84bb07fe05bc0a2c793036e1e2a031c6a7028a123402b846f0fba2f0438480630d81051635380eb01ce051c0e781cd0fba1c240b983950b6e191c24787c10d8203743eb814509531ef416a83d90766034c3a1414588ba0b9c08c808f01a615a403a874304161f82035c6a700d61b04042874301d203ac07381450d36051a0a2c0e701d612ec38486a108de015c0a28bc109521f72350c0850e8603a4776869b8336306430387e080d701ac35344f783d206d20dbc1bd09ed01ae07480eb01ce01ac35586070dca1bac0df81d90d721a840f381630da212641dd85550d1e05cc067869a80d703ac07384bb00d606dc0de8eed091a0ffa035c0e701d612ec04286bd0de21aac303876100d605cc362c5e703d91af607380eb0976181c35c80e70e621de435585e702e620e225dc1cd09751ae6074864c8d4f03a43b9816f0d4e1db404286070e6e1e1435c864d8c9a1de235cc0d70d7117e62fc820a8d7306ec0de86f68d6f05d470745fb8726311a08cc0e90bf6042c08c8d388d6713746cd46ad82ea3ab2303c0e901d6181a355c1cf09511a962b2848d1d010c061e1854885170c04145469f89660592087ccb5021e332a34cc1bd072602ea341c3491d15181e0f486068cf3072c0f6466986961652080c0ff0202309a331c4dd1e55196e73883e88caf15ac0b442af85de0aba325c3c30c9519561e18e788c9b17946b9868b0c5113ee2ba85c087ff1c0439581bf07fe004c39281d301d205bc34d86f9010a1bc41d9815f03da029c2f2871f1ae61a2c20386290e61102e0df8b830a790ffe1ff840b09f61cac38c864d0dfa03a407384e71a76042c695464d8e561c6407485290dfa139c24b810b023234da325c56d0b8119261c38c088c6b31940f64629841635fc737461787660e240f68c470bca17ac02b8d730c4e03241ec8075059a023a303c4ab02c517fe1c383d6810b03a407581e701090dc61d383708043008429a45fd85b62e22042c08502c1125e07480e7092d17ee07480e70829125e69381131a25004e00980dd0d661b9424b80d90d36))) (q (ReplayFast.packedGroup 6 0x7d42524293817206a414d8836835302e43dc80b9035220ac16e875d0526207c0688ebd0f550b7605c82dc852702e4149837510690dfe0de80a70772057a0d4c0b9052620d42b281a886e716cc6f341a98a2a0f1c05c855d03d21f643c881a901720a4c41a816d07c61e0a0d4c0b90352207c06887b909ba366c3d541a9817214541e3855d0352066c1bb8293106a14cc17b839f0a8e36bc1bf84f909e20aa431841df8a6615241b9819b03be0dfc2338dae883f128c1b342dd81a61b82149c0b90dc2034c05c875d102202e43ec80d103960e5429680ad03ee07d41de82b6842f17943bc40d181a202e43288726842b0b746f440d18526192c14987150526107c169870d05a21c44068852904261c6c10a82cd08ba09f410b84d5061a0c9c37f80f90cfe10542b7872c89ab0a4c20f82d10e220b4c3868529042a0b3422e827d042e1c2c381832708161cb42b7854b0abe1052218c2130a51107e1d783d90c8a183433184990526107c39084310e6615a405a4431875e0f64322860d086201d4345829303ee07d429785e10c321bec0578bd10de5107e1d783d90c8a183433184990d160a4c06883490e36107c05786f30b161ccc2e28702883f191c32281f703ea18042f1852d0e660dd439643ff8cd60122149c6c10d9e186c1ff80d10526107c06b86d7069a1b2411a81f8852713541ff80d1083e0ec429780d7019e1b5c3518383015e150c34782930685135630980d10d820ffc36a86d909aa107a2b0c2fd068113562b083c70aca11ec242876f041a0ddc15484d506811b660e88305041e07c40f985651a851b5641d86d390460d24416862d8c5a1f7a1ffc6c107fe1b3a217c42b085e1502367c0d70dcd07ae2b481eb02d22032360c0cf01ae1a8c1d9852d070e02bc0fa81f70c32179436586c28d770ebc3a7467f83e207dc27383450cfe0c5a35ac8310692209a22bc2db08ad19ae2c78e1a883f035c36e83490dad06563ab83490ea505663ea83490f9d03460ac80d1083e065406b83870a5e1084335431383e207dc1c18312832b06540ac861b81ae1b0a0cac41f01a205640ca80d70c361b7437384830dad186e1d883830321107e0ac80b90ca10a6e1dd881081a305640ca80b90536107c06887df0fb21f541c3852d03ee07cc0fa83c70a2a15a473b80b5082e1f243c784990e8a0ebc03e80af0c360b2a068c0d10d5f20b4316c515078e02e441a81f303ea15a473b80b5082e204c3ca862d09321d8c1d7807d059635ec06440d181720344328c0d70dc1034632880d10d52035c35146a98a2a1a32068c75701a21b7234ec3af10191a362b484168cc707cc0fa83af0581189628a83c702ce15a420b873a883f06540ac829b083e20ea210c1f703ea02bc1d98d6a883f02e441b8651019e1da214dc56f05363a0420f848b1011107e14d8421083e1ffa210c1d106f21dbc7408421060a083a210c4ed084207c40f980b5055234fa14dc28d017207c40fb81f50efa0ffc60281f90ade11bc10786a909ba1a3418886250c120a6c331882b063a20da346c81b063a209a331c2cd05aa0b44406831d1d221fd218ec4a70169056605c87270c961a7405c872702b20ec436086ae82b31c2c05c87270e661aec37981950e420f1c328872d0aca39dc37d871501721c9c328872d032a1c8403e831d1d1a0b4416983830e221c340ac871a8ca30ecc331443183e607d41d782c2832b10c405c8727075a1ad432886c10e661a3439681950d9b158c63b46c18a5e065235dc0d30d391ad6218869d0d5f034c3794651886202e4393864b87061c6c1c28711070e3c7c39644318172035c370865101ae0eb432581f103ea1b341c286af08620dc2357c2d10da5192e37386af0c960eb4346866a8d5f02e41c3839110051aa605c86a9103e0e2c40146a987060e143fd468d8a5a0652328c0d707ca1944335c0cf0d45194632586e7015e0eb43284663815e19460fa81f70a5a0e1c30086470bfd192e05c86e0832f0c143b4419583ee07d40578d6a832307dc0fa83d7032a19140c981910c3106560fb81f501d606540cb8d6a841f07441d3820f06e110c602b84310539181e0fb81f31d8236a421440b9817219aa2f1c1f703ea14bc1db86188ba30a742e883128acf35ec160431d83c20c7227dce6f0572082a252cc35072a1a321ccc5e30c710dbe6bb86631af90a9e1e08dfa8173037405c42278992033627681fa806b00d432840b9854e03342ba80b907320b7c32584fb06de0f142b3848b1e3e124411384a48acf1a8c36786ed0dce1b7405783950ace1aea2b9c3310bed02e605c86cc854f02e41e084fb0d99089e11382a681b708e411d83f7001e089205cc0d501720f0c2b68e77019a0374364862d0d461b4c35782cf063902e606d8607075602e435a43ab872e15cc1f4836d05b313d419040b981b60e5c05c86070ae60fa41d586cf0a5e02b436c40b981aa14bc3038e4d05d20b6435186a90d8202e436746c1815e07dc0fa86d50d391ad617486ec8c0f035406e86e70dda14b435183bf0c0d0b661df82d88a6f088c110800f1bf1036e06a86db0a6e1d4c35a871b01b61b5a35ac3bf015e14bc0fb81f50726186430086d70b5216dc1748eef0416015c03a808e8a6f1b6c06c8537015e0efc06e838b03ee14bc0fa86190b521b0434e462d83aa075c39d4607815e) (q (ReplayFast.packedGroup 6 0x2605c8005071e205c1d788270142002441d40a181a202e41c480ad03ee07d4296829b0c3235ac33e830d1af90026002838f104e02e440b83af01a20e2405681f703ea15bc3d78de7013e16a45f58618800b001435480090172028427e8195027e1f3c0c887d4832b02e43da81910f6d04fe06881bd027e37520c8c3490c0d05660e9867881431a34002400981420dd400440a181a202e41c480ad03ee07d429681cb080e02840ac8191075a18640c9c5a90c8a19f41fe8c1307b1064600280d30db9028605c80a102f703440e5852d01720e2405681f703ea18642d486450cfa0ff41ec8d7d0a7e015c16684dd08de0f2a0acc52d000a034405c8389015a07dc0fa87ff075a35ac30c834b0cfa1f946be84dd06460864039413f8bd6189c2f385ab0bca001406880b9071202b40fb81f5027e05640bd8563084a06441d685950c320c4c1ec4191800a158c21280d11036379c3d2417b81a202e43ef88231e721aba0acc5e5000a034405c8389015a07dc0fa852d0c320eb41d781ea827f179406880b9071202b40fb81f5080e0dd4004852d0c3202861d6869c8013001406986e6800b00141c780d101720e2405681f703ea1da400480a10eae06541d6834b027e179430c852d06221d8a09fc00501a21d140de8dd50e810286050838f000a1da40688745037a18940ea81ec81430e3c002876901a202e41c480ad03ee07d42f585ed0c4e1d3c1d7842b06c21d2c2968763032e15940cd81688013034400280b9071202b40fb81f501421d5c00487630a5a1aec6b540a181a200143a280b907120eb40c84009890600143a982dd0e79001606880b907120024210852d000a1f7c06880b9071200241d98190801302e41d980d1071202b40fb81f5027e002429681cb06c2180c2a185b30d0e191c6be863d01421f3a004c13f0012001436980b8827f04fc2968159000a20b4316800882b304fc0c9852d000a02e41d980d107120d2c3f881590b6e35cc2d58645017a0f6402b82cd1bd205ea0acc13f0a5a00140ef413f800a02e41d980d1071202b40fb81f506c2180c2df8687027e13746be815903bf2b743dd415981a202b40fa81f701720e241d986030d0e04fc26e8d7d00120014203882c827f0344002813f037a072c3ef413f8646034405681f503ee02e41c483b30c061a1c002813f08de08cc0ac88070426384c3f882f7069620b20acc0d1015a07d40fb80b907120ecc301868708de08cc2a18647000a056209fc0d101720e241d981f503ee02b41b085b3017a015c78185430c8e0f6416686030d0e00146e4813f046605ee40381598856204a09fc0d101720e241d981f503ee02b41b085b3017a150c32383d9052e1f0c050c0d1015a07d40fb80b907120ecc15b400b8bda1de2004c00501720ecc1c780d1071202b40fb81f5107614b40e583610c06150c2d986870c8e02f46be853f07b2015c60984dd0c7a11bc16688090796209a002c00b000a0bdc1cf856f00120f1c0248ea50142151c278813f06ee11440ef413f84120aa419e40a1878e066c0d085491d3a0ab2024c3c705ee0e7c298823f1b5e13e40cd81a1055a11ac2a440098ade0e3c0028303001614e414940058ade02e40688389000a31dc210400581720ecc0688389015a00140fa81f706c217b40058f070481001605c83b301a20e240f881f30326310c62c800507b231ac323826d0b560a8471480bd191a301c09f8009039e0fac2a284270441002605c877f069a1dd2002c00b03e631640f88c43071e02e4004800507e20fb40248827069a1fd41378bb307fe3212024c329071e0fcc004800507e2145464a85090cea16445d982670091002e00580a108ce158c0ac81f318b207c46218bb3062631ac136817b02223082189c4670ac62ecc004800504ce01242c7865903e631640f88c4307e20fb42298c85088609bc11c4159862602e41d980d1071202b40fb81f506c217b43bc80b9001602840ac43138016028406881c30625119e1c786b50171028605c83b3071e03441c480ad03ee07d405083610bda0dd478387e28143002c05c80a106960c4419cc56f071e1f8c1bc81cf02e21e1a188c4f5060614e41f98009000a0fb42b18c9309d219bc2c88049176502861c783751061002e05c838f01a20e24210846700160c0c06880b9071210841d983d70c8a18ac29c838f07e607dc1f883ed03e60ce4760850b0ce219b427484f518e5002e06880b9071210840c983b307ae191c2d580bb0c4219143158539071e0fcc0fb83f103e6129419c8ec10a1619c42d0866d0016379c36688268017034405c838907e607c4005800503ee0fb405084eb062112961c784678d9a20c21c7c38f08ce07dc0fa80b901a23a6c23dc1d90bce37ba233c0b9076203441c481f703ea3a6c32383d90b6e1a3c3a28e6f04160ae43e4438f817203440fb81f51d36179c06985350d8505361cf814d047d090606880b9071207d40fb80ad0c3216a424187cf1bce1e6a022c241008a02da189c7a301720d243d242dd817203446f3809f0b5a188c1894293904e20ec7108013090a11ec0d4c5170a22039a05cc0d10172119c40181a9071e0e5440f8f1f106906a605c87d9052606a441b80d1015a07d40fb852f05b9119e14980b901a21f640d488370a5e02b40fb81f507260b7630c85e50a690a6e06880ad03ee) (ReplayFast.packedGroup 6 0x19c2f58627080e0f641d888f8816f02b4779885f11560ebc1ec86450c8e1a2c2d58eef1ada02dc21288b50bc2108444640b780ae3bcc1d783d90c8e35dc45388b318123aac26e841308de169c05b82f71c2607d61918665029502de459852d005a0ebc35888a71de604bc456830709be35ac05b82810506013c45a805f0aba164c24e81f48b4f0d3445684070b433c9445a459d9de6211442783af07b2193c2f68067108d16464ff89df1bce245a2c7c387071225f22c5c3631c2d16061c4838312ed15fe6f38ad0843b3abc28b821c8af72ce456d8de712fd15e65788b6b1bce26ca2bbc56f07d510962b1842486130c246f3455f891a3c522aec3b1134e07642aa8e4f069a214471e88fe8aa30f642a1c64f0bda1b2a2a0c0ff0bd114ce6b9851b8bca1b2a1d0c3a1120113de42588db1bce229a217c8491bce22921eac3cf003a037a1d0c859116a394c48642ff9096236c4538e5311c10ac60cd82b085fb2b844c6809f169102de28a80b6803b0e84203801c858f35cc0b3422387660ebc4344167912236cc46540618a6604a427b401d87420f3c030801d074a0baa030c51517c2018200ec3a10ad202d42518499063a033c0e681670d4a14541e3834100c20bf4007801d08b214ac26e83a5094a0b1c111842f07aa102c45c40c1876616d2030c515078e073426a834105fe018406040b786862e1471780b68a170ecc50943a187de0e821d4c2810751142602b854089f307645bf44eb83b20ec4075442f91fe23b44708203069a0b546a243a1874a3b640e684eb074228fc0678bb70182080478484dd00ae06542178c090a121a1c27c88ee885f3b64476842f11ed14260ec81bf1b1230220caced911a6229446488cb038a065429e44eb874a3b64275890d11de24040678f09116a0d1434384f98c4e10ac47c44eb874a3b6409780cf09f2076428488ed116606e40f683b10bd6189c275450989f23b64284850b037e07641d8851b178a140428286491d5607b468d84130bca117c6b981870416038c0ae805105b9146e45d88bf114622f40ca83448a1721ac430845310bd142677f86970bda07640df81ec89f30ec476c88c909b61a1c313842b119513ae21588f688ff0b4423f44e991ce0b4447844db919a234c1a288a489af0ebc47c44d586ca37f2252c387070623fa249c1d903c62a3a1aac34d06a9120675784811bad09c674e8270843b0bdc00a81a9043a3cca240c493090206a223dcd730d1617dc27e8343064e18a2033c1b91ba90186030806688d72c9458f8345159d119e094814688a7139c205431385aa37620b3c129078e07a425581670a32146c189444d8956169a163c8911192234c46688a510c6232c1a283b300fa0b4414082c6887705bc446442789fa0df2210c56f039e12342c383e286cf12ac1b38e7706c60df4289850f07ea068c71b43ff9cca07fa1fac1ff1e35019e033802287e7113c28e43f188de0fb65e28eaa8797070c05e438f88de2f5219ec20305390ce610e8322862707f46f843118c6e07da172c3b305c907ce0f981f6861b0e1c1ec8da30c710b961d78a1e85bb049c10442b78776346a150c1730bcd001600286a6853700142ce4101800a0402006c00500190a4e0028e0a84df00142bd426d800a1602120c0050aed0826002861c83ef00141fa41f5800a15e20f9c0050afd06c624781b083cf12742a8843b058106d61c489ac833b0b9429e4191877a2d7a0b1c48f1bc1054e2db85b90afa175c0a9414187620b4405cc281008736cc03e849f1c8100c6021886d01aa00c448183af11e500c60188903008602e2018c04310da033c018413f870e07ca018c13f0ade00c209fc13f11e6241c7798853028223a4215859b119d05064838853120a3bcc467859b07b20b3416988dd008e23ec72988ae827f15a4018c031120a06441f588e903ea00c4482819107c20e7c47d8ef310a60f6432385ab1bce22ba018c04310da00c448382091792226a018c8531de6233c018859b07b100c64678853006223a40d7847a80d30b4424f8efa806306442478853039623cc034889b008621b40f38129119e3bcc6f088dd05a63bec1ec84990c8e09c426281631aee37440b984550a4611646be819d0282371401884dd17aa136a034cef310a6078c2f0849f0d1e1a5453285ab1aee189c16682d31afa237431e813e8087010c48180690caa082444d4043808615a40344043832201a429980c303ee02c40e68209113607a409481b5025207a4255837d1b2a010c26b844f03fa3632104c16f119d07de1e78d1c83eb0b4447941f38c7206566d1842a80d3241c034889b005223ca0c3c1e50a5e02bc6b9868b030e176a034c90700d206441f7819480d301a40c8c191110901a64828907115e07140ca81cd025201a44748391119e2f141a2853d0a7e23ec0f8c4dd08de05240f5cdc506450656467819502e222120cac195120a15bc0ca8905115e233c42983eb11d20e4c0cb88fb03bf0e7c1f04197813e0da20cac853119e06f40c88885025206546e8819b0a6a2f0c2f2419583ca1b120c8c171119d05ee1ca85a90cfa04f4119413f808e23ea068c1e50bf502e606a886c814315941f04045889a0112004c2fd01cd00161c780d101720e2405681f703ea001440b83af0012028441d852d0c321914215817b1011028600480050671))))) (q (q (q (ReplayFast.packedGroup 6 0x379c2d48d731c21012620f8565009106960c78ebd09fa08a453a404980920a4c156820d09e20692352c0d313b11a8e069816d138d1a8617f8b528d3b14bc1778e391a05012617b804881cb038c07285da8d1b0e2c33e428f98260a3c72c438b876a39ea19ec38b05020b3c19e467f89560df42898ba8885b0ed414082cf0859184603e86108c6b0efc057852f0c6a1ce232fc65f15b919e622c848909990d1e0e583468ceb16fc3034671859e0afa337c5f10b5119b61678a6a88730e4c77740b19a8e35841308cd281233c141228438801b0244006406181620734030466b8ad639fa206c5150819198e54e85e1163919764a3816d12610ffe20f83e107c639941ff83630cb916262c486ac899f133c4ba465f8b7a1a54681465d89da156425380e68ca315a45e5427185a209c2325c9cb02da276a324c87b0cc2212231ec2d1129118e60bd81bf178a061c09982328a170ebc2854049873e3a94024463585da18620ddc1bb037221da103c20712fd064e0e58385032518ce1a686aa8c6316a46f3422385aa088a316c2d505a2260a315c1e30a5e3aea312c49f05a62992311c3af1b4e10aa30ec3af07622892139c2731085186e3228613875e10aa034c38500d10dfe0ee837e8c0f14b4350442b870a10aa149c56505250ffe2b183fe88530d2421442298ac608a2025c1d700950d9e2b183668c070074018431d8ad20c72080c0e3020117ee0de863482bf075c0af429987620a622a6c1cf091a15322f4c1d503b2075c4ed45e3871206f407545dd8bba2c741698b0e8bbb0b541688b10899f198452642078cc2295a0f9cd7d099e0ff4119805b00b211c423981f2840b081c10281f2887b15bc21e45b5875e0ecc4fe427183c209c22d3c94100ce24fa2d0c68b0c1a078c24f8557058213f472f459d9e1a25f22ccc2e7064909d613a85e08b2709d42aa455d91ca11dc440437191920b4446540f78036346a019c0f700660dc2142ced1050a290a271ceb50179137e2908340893b213c168884c8293199432e8148890304740888d38822f047408b8d2888f30774060442586c637fa1fcc4d5064103e61fc80f8802b005429543d58b6e35cc2d58d770c8a3d021bbc2350685044e64f811319310bfe2198de68527107c10680e7094e0dda142c1c5038625f2055c389069a02aa141c26b04be32fa120c1cb048109c603e80c084831a3c7a28694845f132c264845503f9088e16888d8832b074c0ea888e80bf04ac073404d91de0b4447c404b83b2074c4fb401d803a012c779804d114a212446581c300be233412086450c8e16ac6bb8ef5017a35d44648059119623241688281114a025c306868b119a0ebc05686bf0652120c46981950a5a08cc27084e50c3211c42ee82f503ee0a4c0f3822f11aa088c354807b10c509061d7842b1aea232202fc3af1ca6379c46985ab0c8e10ac2bb88c8809b00741e780df00be09040264223875e0a0416882c2809b0a1414182230096017c00e8ef3009a193c2f6806709bd01361d7842b07b20b34026827111d901361d783d7085602b40dc8303048604bc194852d1aea22ec0e9817500ce1aa471e8c470bca23bc1a785db0bfa1784319804d08c6049a142c28304460ebc025805f003a3bcc1208857108e102c03384dd0bd632ec313842b10990a0e00e83cf01be088c025805f048222cc6ba88a905a21aa42d04223803a213c455805f0506088c43484070abe23e40eb81b911ee38f42a984fd09aa0f343624283803a213c455804b00be3bcc120849d11ee22f46ba81d311ca17ec14b8a6280bf00741e780df00be007417f82830b4e0a1400e82ff00be0a0c1d78ef308560f546f385ab0bce019c2bb88ba87ab15dc4734285803a012c17f805f05063bcc35483a108ba166c0ec83af08560f6416682851ca6379c47685a90d16300c2aa428591fe239c60185fc85073bcc3548859050610842bb884300d22132141cef310a2215c273840b108d017e1ea801d05fe3bcc02f88b3084a22d42108577111a01a4454405f803a211405688ad00960bfc1d78ef3025e14b424086470b5635dc7778d6d18123aac04e84e3060e18041408283050a017c2cc865f08f112061d781bd08560f6445482cd08ba1aa445a81d90cf612642aa868f0b5635dc31e8c0885ff22ac42788f11bce16ac2f38067117909c624783c901660bdc5578213073a09c474880148483073c24040b789ba102a025c01d079e3bcc02588c7114a212446582d3075e0f6432385ab1bce23346bb81c30906234c0bf853d079a13741ce832305d61994657404b803a02dc2ae83091de60bfc11185e30b6a075c0dc812f0bca179c6b985ab07ba03247778d6d1bce00f4025809b012e167416882d300be1b1c12085928b3b23c4241859c8bc72194169886885ff02dc184801d05fe179c2dac06709ef22f416988b885ff157418481b91de616ac7778de705fe120c47882d309ed0bfe184855d0b56379c1e480b30b3a0b4416982ff11ae0bdc1ce8271043916766bb88f711e20f34609839d11c9157642582d3109d0c2645382d3115502de00e83cf1a3a0074779859d016e15742418309075e0f642d3c6470c9e16ac2f68de700ce22fa184c8d911e20d34184455d8b3a3bcc24e83af07b2191c32785ed00ce16ac6f388bf09bf101c29a88c4893b23dc72988f1117a) (q (ReplayFast.packedGroup 6 0x1736069884901a605c442045cb92fe17144b145b18b8a16c403344758c7a251a236c3d31bb20d244c341ad835a11b2104c6470b5605b476f4041808211d410443eb87d62be22e3c2d307b10a1e32286470d1616ac3308287164115962b48e7687d707745ec80a70d062ce2062c4ab0aca031478d40e387660e2427c83d903ae0fac07181868177072c2d58d77182a02ea2d6c4ab099315a426442999b7a0a622d0c1711091160e053815e8ac70c9c703844504f913fe1d9861c88bf381c0b242e5919a0ad60b88882850f2c9c2e28af4848b081c59342318c922322104c0af07ae19146b9864703ca393c20e820b1b320ad422f843709fe0ccc1048d6b057a014c14341ef875a0b92048cf050122091411881ee8a3b09446ac448199b232a419a8cc8822f045c60f43fb890230721fbc1c7071202ea065c675019506c61fd83f70a39019603281b08ab70d342ad4275869a09d22adc3b105a609d20a7c4c9099611540a744f189e22cba2a5c98f0052265a278c975052a293226bc01d1092234c14a887a896b36cc597449582da26fa248c16d14d90f560e583d4889f05b4539444187120e0c4d48029133110ae0b68e8d00fa07842c18a7287bb2ca40148b38801b163c0f083b30ef60f5c745807d0c8e25d459787c70b563ad400643a3870e0e24491431382da270214dc3890706247a0dac3870369027653f8317139a0ecc14d888d01ae24fc04e8a8b06262a0c0c98d7315ba29f2189c88d00c6110204ec88d01ae24fc14d84410f120c5c4e6856f0abe15dc1ff8a8715062a3421482ef013a0e8c323429b862e27340eb844107661e2430180d7127e0e240de844f1516018c54181931ae60f74064831305360032189c317139a0ecc2278a8b0882180c06b893f00c62a0c0578789060610ac540834d06260b54323809d1e5216ac1408c35060e10d2215c44100c62a0c18b89cd076611740c88a851c5612d4215444f8882180c2b7855f091a15dc7328a870b322a0c54082211e61110653f817114690a6e2d5864708562a1204ec38903ae0ecc32286471ae616ac1ee80c91ada3bbc04e80990535003601e800d01750fae1d98d730d160f740648e6f188e0da405182b907d5107e1c4838312950fae016829a862f034c18b88a487c3191c214438f87fa08cc02b838e877f25d4169897087470a0474d419d833a25da1afc39d008e0f3458a433d9aee067216dc2db008d0c5e069843a860b0b9c60042ff84563002156c16d12650aae1d883af13410a8e4cd834913310a0e1d884d684b705b444141b3808e238a031c2e100ca123c1558062826302bc0ee852d15ba16dc2d5857d02620ff2065c1e1019504d60ba81c10bce04d42e48182834b15a425584ca83230b9c13f4137872a14b40bd8003026e311a089c1130222047467741358a5a17942f385db1aee04d20c2c2e101e5010e021815b82b60a0c058415b84b209941338cc28093334c7698253198d010e12d8cd0806f01240218063091a0b846f980371c120a8a021c049091a056c2b784210b32124c0218aa516462cb458b8281093e0b3c06986110309010e0248421032201242b7848d0b3210840ad83bf00862b8c5448ae7055a2b7a021c0490842157c06b804313262adc3508b548323034c0c2ca03142e010c4f4415b809214e40ad81851b620ffa0c2cb4102b7034c02481cf01ae056c032849505460fac6eb8d8d09ba158c5b48a3113620694577415b809215bc21083ff02b500160028e1c82b72bbc0218b5a81d305b44ec40c581d2113c0b240bf83222d02024c0bf0092294a05fc0bf02e22b5a05fc0d3017e004c1ba82ff0ade0de40cf819b0906035c759804914062cec57d8175018a2a940c2849917ed03160e081210c5606cc2db815b018902fe05f822702e205ac55240bf8382012459a8b2315f605d406b80bf12f508fe1d1856f091608fc276854b0336124420f81ff18c2039a17fc049168105362458565083e0c140a6819b094e156c22084c2817f03bc05f4229854a023a113c56f0746122c1708491044e08fa05cc3bf017106460148b2c830b079405385071bea340a08fc3b9032100ce0e883a71cce00ca021c049039e12342b781df0b320ffc1f083e306ca0d8c1c084dd008608a45ca8185023e034c513411f972a02b404f86a5062e0eec140849f023e034c4fa8a0f0d5a0b3c2d085c6823f0eec140852f03720bfc0ba86ad0d3a171c2e68b4b0bb6182408f8d6f06790bfe1408b011612080c17f431781a628820c2c0ad03722c345b48b4f16c605d404f8203030a171c2e685cf0c12182c19e831700ae0d7c6e342ff85de0e2c30f4229890e08a40d28abf16ba2d1c156c49f050219c20d2cd9b1bce069454a4229958e2da417f8b62808712342b7859907fe035c4a78989136226741678281045226741dd8042834b10cc582418182de2762024c04902e22902024c049055a05c40d28a4702ea0d9c53d81b90ade1adc53b848314ea027c6cd8de709ba16a42d68d730ba6172c105818100ea042c0c684fd068613542958327047e12bc0b240bf817e027c6da42ad81ae0832149c17114f503a620f837d1cee0d8c074420d82e224e2024c20d009205b453d86a3005229ba114c0d312410126024820d82e228ea024c16d148e035c49c8049034b034c4e340499482069453b804914ea) (ReplayFast.packedGroup 6 0x2ce201ec2e106962c4c22e81a507d500e609e800b04360ecc2c0834d0692061401e82290b5216ac32383d9007235cc10382cd0bba02a47298b2f08ba15bc60081911b1603ec20a42079b66184c54e40398766191c1ec81510152070c7298039095615a40628e73167900e6054868b1ae60ecc1028a4d00722cc2102c61309f62c9a054cacf0c262b4201ec3b305c2081410381c31bce394c2d485ab0c8e0f646b9803d096a2a9a01ec68b1ae60a3411a81e11b66031c0648a4d05ae00f4090823f0c2a2cc42d280a8846b122c54d845d047e15bc5548c390985081e1d9809d15a236cc01483d515b608fc56c4205876608146f38e530b5216ac6b9868b0c8e0f641138b2f167a113427d8b42840b0b841d98acd15aa1174113844d0a52023c56c8adb054a090461c84c6830b04f41a4834d0016086c4aa892d12e225e422e82e71802064411a823701f625d40778caf05a225cc0c289431b7e01f435c8962830b089c226808f12fa25fc1528345098e19f424c8cb2827b002c10d83b30b020f5c32385ab1aee08145698977149e070c1fb818501de04f429f8d2309162cda102c00b04360ecc2c083d70c8e16ac15c822912e60a2400582b904360ecc2c083d70c8e16ac11489731aee1674322868b1ae6031410381e504163664737841d0c5200f427e84370a5e1c1c32386050c8a0ecc057897505020b4403c849b071618644bc82f305e20d0c1028dbd053a0b9c20742b98016086c1d9858107ae191c2d582b91bce28f4787805705c2023a15cc3b30b020f5c3238d770c8a35cc4aa834512fa089c23e421b8b0202cc48b89df13fe164472985ab140a191c2b78429140216d41ec821b059a0d344fc845d1802064411a823701f6381c20a4289928609c44ba422987ee135a10bcd730d1601fe2b98d9880730794105807f1b31002e01c81790015065e2998db282f306f40eb861682ef0dec096812481c706f403380e30bc9049625581a50ad216b420d83f48247075c1d985e2801705dc0b88929126206e449986130016193a075c1d7076603aa03fc68b007a02bc29785550aa60ae421b807f0bb602a40c381790a1901fe091812500fd05de0b889290372085c0eb83b31ae61a2c0648177093a249a0bbc935070605dc1ec8429126e113449e853b126505de49486471aee0d14113893a815302bc29781870bb605dc05440398166065c10e80390166187c11480b31bce16ac2f3806702e226e2114c0b313ce26dc4f1834d052a27844f5845d05ce15bc0c882290b3100e614d8289066e00e42ca83d7075e2874729862b0626275219bc4971bce16ac32383db02e2272a184c6131239065e19b82e101660a6c3088197061200e431d89c3143a0ebc1ec82d3141a19240b689d68c9312ac5cc463b9bce394c1a485ab0bce019c31589cf02da08fc4e4462b8aca03141e38a2c86130a6c48f823f1246139c2058914832f1844059829b043a0c240cb861f82e2270a1e4c40f1e1d0cde059829b0c220cdc1e4803907ae0ebc50e8e53047e288a308c0b3051115761fb8a4f09af379c51e43f78cc20fdc58f809f159d12766d989328073191c0b885ab0071125e24b8a1507ae193c2d98661138503161bd819f018911f64a18db312e90f2614d891d075e0f5c32785ed00ce245219bc0b3043a168c184ca291ca628cc113864a843b02cc10e428982e226da141c92d05c2061478c425b881e3bba10ec171121d06260b88ee10422272a059c0d301663afa09bc4cf163902ce2c680b304b606240698031019e0a0c76d8285079237ec27e821d051217e41b881d91dfe1a3c3458d770a7e1574168887f115221340568e3b026d0a26059825b0312034c01880cf05060f246fd84fd043a3b6c78084d711910a0e12d818901a6120c018421d81a6222c06788590166013414183368167096c0698189006202cc1ce82f70792087423e82890c750626067818906121274069887f05a2220224ec611093a0c2406981890c3e19842d4868b0b8a0b4445e461f81a605c446446118612034c0c4804c893b034c0c4849d06111736168884e8613173418480d311160eb4069887703860e24790887a8b9b0c240698840866f0e2419b88ee86130eb431583890312034c18483d90c8e193c2d585ed0462198431e88ee86130e2445488a500ba3a4c21c418981a63bcc0c4884111160c2416680d304b63c7c444804709ef21f416988808613034c43d887703860eb4790418981a6096c308861f03120c241668f1f0b9e011c27b85b10b9a19a446345cf91a616c446143098c3e062430880d3109216c4423418981a6096c42283090312122c2e7461f8c22034c77983ad07b21914327868b0bda171430f88b70c7b0704108462b81a6168230fc17111491846069817111a9173e16688b3008e0c220d9c3d90cd20b340d945cd8c8a193c34585ed0b8a019c46a43259496360454e42b58bce019a12dc0cf01a60ad4466832504b60ad62e686a90569173606980310852191c2d5842f01a600c421486470b560c9418b8de70b9d0c962c682b5856a0c9406988cc84b7034c12d8898856b0c9406982b4864b034c1c185cd0c2223541d888a51bce394c2d5864704360f641a682cd06e2231c469856f09160c92308c5cd0706034c77e819702e221da305c0671189174e0ea81d912a5173e420816d1085))) (q (ReplayFast.packedGroup 6 0x2bc0758a9b15e607846d981751d5103ae07d82d31e862a8a006c09d159a03ac00640c5965e2a9c07d8b18812b002c091807680e300f41d98077005a002c4aa892d12ea07040388973070a09c409f8943018a25f2038c97505c205344be858f0246250c07d8db312e20cf42db403d816600b448b89bb00ee002c2da89fd007a0254170814d140a011c038403d816627f42da89bb095603140b28a05052a27ec170803d00e301c416989f880ef00b4059818500ee091404a82830282069454f8b1d0cde133a0d2c029034a2a720a0c94312e605044ba4095937627444fd89fd0412184a03bc313005a061412281e50a5e0c841c480af01663a240058077066e0a1c3b88a4b14aa184c16882810326191c060841914ca18646b985ab1aee01ec21b8d99012a07ca19bc4f116390a1e0f28389066e0f640608a650c8a191c14382bd0b5635dc31a866106c6385c592433787120b3416b85a9079109161228b270c462cc2190c313030a02cc0168e89001624b44b9897f12ea07942978385015e184c1688281027e191420c861912fa35cc6cc8333090625e2189c185016600b448b8309937627ec33085ab0c8e184c4fe4283946e00a45264185850602cc005802d030a0c2478f828505e310c478f8389073a0a340598e8906260bc454f8a4d165e2c44090804116562bdc0c3867d1c2d0bc62188f1f07120e74146802905e22a9c54d82d300820f6455183cd0c8d0c4e5548b1b01f62cc2184c917140e27441c4843113f227f40e3c1e30c490616059802d1d12002c0c28283038e295c52682f183ca0e241ce8f1f0862295452482d307b203045328647057a0d1c1768e9a85af35cc34584fa838f071c1c482e1073a0a340598e891e3e10c4038829d055a2c44597804116560f3434785b70c5217dc6de8e56808314bc1a58040855b10c478f82e105a62c645798bd906be1a3c2db84fa853b2c6c1698b3080e30e240384283805a25540058431077e0a0a0c2c00b016600b4744891713fa0e2405989bb05c210c44fc82d300e30f640c28646805b0a740bc829d00e200b432e838507660b5c13882ac85af0e1423a83d90c9e17b42d3429d80e200b405982d7053a02cc178816d136e0bce4e086130c9e17b403389b885e326d40d289d4853b02cc016807105390b5e487891b1222082418442b984e20b444a98f2512a10a7624a89d28533152c4a34289813a00a44ad4133870a09c2038c00b00e2048e1bd812d01c712ac2b2856906da0d8c1fa84591d4a1312038c0e3001600b4038828500e20b9c0478057016604cc0eb86170766048c0c4829d046b184c11a418982e224c2099cedb0c3a04cc77785ab0bce0622099c90f1236247409f892280e30b9c0478071026509de4f1861313c904ce1738c010ade120c5fc84b881c700b400580e3076604cc1c4807702e209dc14483d90c260b5452d4289837a02cc32785ed031109de1c483b314c2296409e8a68836b13e43094133801600b40718077050a3b6c15c8132824724a44ac895b027e257a071c0b30072087403b81b501c626fc4e589c10b36184a071c61d01c6048c50482951421048e16a812281c70f64323864f0bda038a0dac9b713c60a544f541779412048e1698a1281c716ac330863d143503864db866113c501de1cf80130ade3c5427a848303620de40cd819f01c20be4190402d80160b84016814d050a01dc218824105c2053407183b3080e048c0bb81b502da29741bf8a44836b19dc0af417787120d2c17880fb092103ae07d834b15c9038e14c84070ad2038c1a581b50696253407d899a81c7358c07583871dee0b4c4cf407785c205dc016403d842635d470a8276805b002c0168077051210c41c4839d1e3e0b5c0718029085600f40b68a6d14e2194c70b403d876600f2071c09d01c62a441c483b3152604f454b42f187120ecc55c813d15850b5e1c482d705e203ec22742f182da297a16bc38907662b2455e813d15650a2603b802d001610c478f8289053324bc0b6894485130a24142829900520ab214cc3b31292254427c82d31b6d0a264a989a1131a26cc12dc38701f509060598ec480ef00b40598ec8805b002c03b824105c200b42d585e71e0d090600582e1073a09041098d7504fe09dc22d8e1502ca07ec17c831e8483002c03b8f1f050a0a24120825b02660ae41c389b312be25b403385e505321932099c1d7015e24bc4c589571cd204cc4b242b983ae0ecc05782b9053a0f6416989331342267c4b3852f0267019c0ba85e70afa04cc531429d8c9e17b414e42b9876625844ad82a585a63c82120c34b04810a2614483871366267c27c859f1ded0a261d983d70c9e17b4144829d80ce05c4495428982e224a212dc171126d09060b8892e846b05c4499407785c202cc30e821d071200b42d585e70c8e0f64218807705a6278403389ee80ef279403389f2805b0e2412d400587660e241eb86470b561dc451e8a3707963bd40f0802d0ef63a2c03b800484530d2c52441a58c46198201ec1bd007904f62a185c6807b057c198802080730e241c2891a8017002c2c0821b027a00e44bb8a4f007a2c7c1fb85ab0c8e184c594403d949e0b8401e8aa1165236cc2db81858b560f2207dc1e100fa0b4c060403d85c22b4c1d9803d16662ca40478057079616a42d58d730d16191c1ec84fb089a) (q (ReplayFast.packedGroup 6 0x8244c082a5131d08260dc82ab0c5a3c820f3c1d1000a018c15581e713020d2c0ee41e783ba0d2c10b861b130507765ec852f03ae02bc15d877b1d16393c1998d6b057a259a0e8c2ab01a6246448e892500820b4c7918922807300e4032829a838325241d789510aa22442075c2d5069a376410180eb0c8e31fc18386d0827b06fc1f6412b85aa376410183a88177034c155804112fe26cc4c689a1124a0e1c09e4041800a12342b785990556001424681cf0ade15142768daf06c60d946eb8e650aee3b9421080bb0256039c22a84cd098a0b3424c8447038201040e881e30aaa1a4c34a85850c4e0f4c1a0846d0546261421689a283a305bc4bf40419286254c02085d30b2507061558ee5128e265c4c8898f04ea26020ddc0d312260a244b04071875e01c20d2c1c309b106761de82be83330e5c31f414d83ae053208fc3b3023d06462b783fe82ab0274544415383b6054a05dc1cf1d2902ce1dd81e68083252c1a68944801b0b341ec86470b5635dc1c78346800b02ec002800d10f5001605d804101660554006800506e20c341d98862800b003400280bb11a5061622e819082ff0eb41d98a008067145c1bb4005800a07e422a856f0066045a0aac0bb0082003446440bb801a05c4020887f0176184c440414f84460f620a2c5eb0c4e184c434414185aa0d52075c38505aa080c1a680eb0c8e0f4c1ad83590ba103ae302862106b903260e884a8810728641688a2280830034041887b000a010406483c707a2020c00680b310c603ac33e8565058d0326002804107a20324041800d006204dc22b83ad11a6231c1c3834b07ad04de0188429119903260208083001a00143238d7707a20324075c8a511a6136c0e08387177614f2064c00d006219146b980b30106218c56e88b68083020c006887b0166020c0068041000902a623084a10b86199a020ce8910c623541f288d3070e010433e86870c4e0f6416b88ca8083234c1c388a503820a3426d8f1108ae13744638bb7008200c2041c0bb001a05c4041888b0166216c1d9800501523c7444485ff08ae21f4203834b006102ee006817110ee193c2f6806710f1020e0b8800d000a02a404181451111020e00681710166216c04183b3015200141c383d908ae13da054c171001a001443b888307060f94444845310f1020e0dd84f88103160c4614077861e10a2038c2d30c65003606b800580ee0e2403880b30b6a0034002837107b2191c2d58230800b0014059807100ee003418480810ad205040f484ab06fa038c289812d17510016059807100ee00341848081060616d41c480ad000a01d4122852f03ca082c4e280c10ef616dc6b985bd0b7e17742d586450d2a090c09b80a91cde3bd4159809706c20cac26885df0c5e0d3a040c00d00e202cc2da80770712001403a821b0aba16a42d585b31ae6191c344820b01920f6412281e100460d9c19b82d108d5008e1038a9e801b02cc1e780df02fe01c403b838905c202ec01180810ad200342188407149a03ac5244081805a008e038807702fe02ec78f828505e20014038807702fe02ec78f839d05c20e2403a80810106053c0f2820b018216dc2d584e300ae19cc10f802305f60d1c1568b2e829f0e245a18047053a11e457f40bb82fe01c405985b500ee02b40028075030a0a1405d814f02aa293c59b8b29154214b40f08db3024235cc2de8e3b033102ee0388077000a01d414280bb005a062205dc389015a14bc0f2820b0ef616dc6b985ab1aee138c05d8de7149e2cdc71d8c6f0a7d02ee56980bb15b106265a18b391ca62b6a0c2c075044e08fc0a680c90b6e16ac2bd8095005215fc1ee417f80e202cc2da80770712277c4dd886313fa086c0e182e11e3e281402389f905a60f6432385ab1aee3c3c29f817f00ae11bc14841559bce394c2d48aa71ae62ec20a7c3b315a62b6404e83d5176105360f281e11551025604e8de7154101de03b80b31b9501de0598071122e001403a807712e625d41c282d1018207744b1407780e202544bf823f0b1e02cc48b897500ee25c407d802d128501de0388975125a02544bf823f12fa163c1708955038202cc48b802d128636cc2db8d7700ed02560598071122e001403a820b0b7a1a540f28955125a07044ba85e1128602541df80c1044e163a04ac20b0b6e35dc17082270b1e25f403bc345033901c605983cf01be01c4002809500ed03860aa857c812b0ecc03a807f83ae03246b985e51e0d01de0388077016601fc0b882f3137d01fe0708da704ed01de1208071005a0e24059861d02e226dc4e080770bce17ac2d586271dde379c1ec805713860b4c10a89bc80ef02cc29a89ca80e301c4002821d00ea0ecc0eb80c91ae6191411a818880e302cc6e5800500ea08741d981d7019235cc2f28071005a05bc2d34071876601d40eb80c91ae617940b88929127a06e4108403d92da0d144b4402d8ad20b84255837d0a1e053a005c68f0b6e191c03f83d6800b02cc1e780df007a01dc016800b00e2001404a814187120dd419b81230a5a050414a8271146d05060578acf153a2bd40f08db302ea0c942db4123964a09c4553400580e20e2401e8077005a002c14680950862101c0068a5104520012006c2e1029a0a140578303086215a420380c50a5a00340918a9f15ee2cac0f08121027f05d463d8adc8247) (ReplayFast.packedGroup 6 0xe41c485dd07b2191c0158dd1033604f40c4402b81d6177401180050842194400d812900960ecc01c8b3716862c945978b190a5e04f40cd806a803700140158065011e00ac002802301d6012c1d980390ca20b9c0c2845d060a08041158095164e2cc40c982d1050218340d5801b058102561828185000a008c01c804b1b8a0c9c0b9868f0b6e18a2047c02b00bf001401180eb0072012c1c4865108420b9c0c28b43164a2cbc10081e5017500ae0028063000a03ac02583b300720e242ee83d90c8e35dc0ac804b076600e41c480eb0bba0f64322800500461a2c6b981290ca210845a18bc30c52066c57e8dbd029200aa011c00500c60254075804b011e008c0b1818508ba15a471581168047023c04a80eb00960ecc01c8389000a153c173818500be38ac091817303961a3c2db86471cde198c103820b004605040c9408f812a03ac01c804b07120014055855f0246023c166818508ba08640b185691732030623284a703fe0052047c0390396012c1d9838907b2191c2d58d7707fa14fc02b846f0072012c1c482e70b32023c2b48075029a0302055c09501d6012c1d98039071200142a7855f05ce117409181cb0156031407b8e6f05a206bc0c98a9f0b6e082c0a0c15d030e2bda062c68f0d2a06bc2de8627040e2c72055c00503ca0ecc01c838907b229940608647093201d40b984c70286023a04ac0eb00960ecc01c83890bba0f6432286471ae616ac06280951b662c4459480ab15a1031602583b300720e2407585dd07b2191c6bb85ab000a157c06281cb1afa14fc1fe84dd08de015c0fa412b8842001202fc1cf0ade123421e83e31cca13342048c6908aa017a075c04b02f200e2041c32b051e311a035c28100720e24056800502563644075404b800a01ac06980390ca2108427f8063009627f450289fb05020b44041818508ba0c141738201045606ac23784c709320b0430681928107001403580d300c6012c4fe89fb05a219442108a0509fe27e404189ff0c66277a041c00500d6018c069804b13f6108450289fd0072184c3238d7702b1012e01c800500d6034c32884ff08420e240a0818508ba0b9c1008083009638ac0b9864707b205dc729827682ef28541688a1c809700e41c4800500d6034c32884210282117417381850402020c27f8177009606ec16889e48377034c4f1404b8606090c01c800501a6194427f8389009606d471e83d70376284c4f981af056906ee02582d10e92286c4f885550aa616c420585050a02126c1a784e5062105de01c80050ca2034c1c483d91e4a27b402581b4810713fc0418a33144628641ec8efb0c8e126430284c708de39520a0c039000a034c32884ff071205dc1ec86470c9e16ac6bb85ed1ada06ec0a08d7d038227b44f189e7060e3a6c14089e48383394c0da81d91451050600280d30ca213fc01c838902ee0f6432785ed028106ee01c8d77000a05040acc1731afa19945bb414180720014210865101a614d4519407196560d24594406b800a018c0dd856900e21174035830480e306ec00280d3032215a40a08a0513fa277c4fc807113fe101c500834b045a356c6de823908860fea0a0c00501a6064401c83890282193c0e085ed13d605644ee414182ee0f641d781ef0a16282c20381411439070632785ed00ce273c0ea81b4837700140318039071207040dd81d101a627444fd8a0708fe27f20e8c4931552076c57f41bb8072001454c81bb030a371406984ff037a0e240e883d903da0a8404141d1837a2dfa0e0c039071200142b7855f091a16640e080d313f2274450389fd0ab627fa0e0c0050ade12342cc81bb8072034c27f81bb02ef05dc16a82d1141506ee2f481bd07123be20dac1c316fd048e0918b2e82c72aa45938133166104f61d88389096103ee15e807b00f21864136833309a20bd207bc663164d00e606b8038808314541a04039800a034c01c8041122e25d42b486510322250c2c7813301f625cc0b18970808300e4002865100720104173856908ba3004035cd8b07f5010601c80050ca200e4069800500820d5c1c0838701420e8c77b8edb133e254424782e105a6067424c84c8808300e40698005032205bc4a4894505a6070201cc0d3000a00e44ba897f122e01040f2858f00d60b9c0c282010176018c4b940bb85a2184c09e80c080d700e4020858f12fe034c48b89750052250c0f282ab077e0f64060841914ca191403a84fd09321a2c0b285cb1b7a0d0c4bc403981a6001405d80f7007206d4094820900d601944d341b5870a0a640328441083d03de05d82e701a6001407b89a1124a061410081b500c6265a0dac2d10c263b1c09ec64700ea1814284808e81ef001403180f703760744155804112b207744ad82d10c263c94322847b135903de00280630372074405d82e70556010422e80f7036a265479282d70bca084207bc1b9133e03dc09e41dd97b2077410b86450c26259a0ddc1bb03a200140f381b903a202ec17382ab0082117415c8949133e194c07b8eaa83a3034c002891d0082248c79282d100c6246a05dc0bb000a0744031820988423b6a0e8c0bb03a20e1400281e780c60a620e8c0d300820e8a05dc0bb000a018c10489590412079c0dd81d103ae0aac3168ec71df6106403a849909fa05946de8f21037e01041a189ac8413001403181b90556)))) (q (q (ReplayFast.packedGroup 6 0x70c1c480ad00ca0eb40a8845d010207642fe8f251c7a154c24c82cd086e0cac263846f04662f0433e828f0c320acc02780a8810300f4039806506920074034804d010200140e183891192232c04286128103019409184e91e4901362e78064808f0e741c48065075a003200ec081009a01a41c4803d00ca0d2c1d68073001600741d088e3073a0036109800d008d0206026803d00ca0d2c1a48073003a2dac2188b50809b01cc0328069010600f41a48081000a0eb400e81c3071201341ec80858c8e35dc0b9853d09ba07aa040c00b003a02ec5b54069807a01941a580690102002c218884a810301941a4800b10a101a603980690102002c426884900161734792403d803600f403280850b2a191434580950b8a168c45b4095810a01942ca864f0bda007430588d4810b021403283ad001602541c383d70c8a1a2c2e28846812b25f42d8896c810b01941d6800b003a25bc4d9838707ae19143278d730bda2b740338d9c8107007448640698016215a01ec005007a0e7c0e7806900890206005801d10b100f60058081134e020c1d883d70c8a191c327868b0b5617b401e80651bce171429a8af8807b002c04089a701060ec41eb86471aee1914345803d0b8a0192041c08501030204002804502523a82040c00b01d63b940398031075a0f5c32385ab0102020c0dc84ea8107002c77280eb00620eb41eb86470b56002c06540818016007405d85788017006c067800b10be0204032800b17b2228a040c00b00ef007445a400b8106033c03280950b6221840228005019e019404a81b9075a01cc041807701ee3b6404081cd0252002c6bb853f03e214f203bc0650b62027403b88be813b019425281b911fe0d2427540958106033c03280a110c5020e0398065075a033c00e890d10e6071446a8583118901ce095804480d312342c3854c808b0114032c0050036180a022c08300d201cc00d809503b2027400283ad00ca011418b88431de6157c44f81b507b219a41668047112502760ec8065008a0c5c4218897112a06d430940958036019444840838036019400e88a080d301cc0328045062e006c421809511310196039809d008a0c5c07d8045062e06e404e81e30762001400d86031de601a40418077018a01940da85fd0cd20f6424f82cd008e2362032cef303c6213c24f85e1038e299434780651095031642888f1093e17f2041c045062e0274034801b000a180c04180c5019219a478f80ff88622382062ce6110ad020e3018577018901a600d8ef3000a180c0dc81e3076214bc03480ad019202542cb83d909d2157c2fc85fd1c7a127c2a9808311c901a64278069109903ee0f1801b01823bcc4658849093e071c53288c7059a0dc4023801b000a234c73080c0819306e40f18b7e818b215c04a88fe8183006c002860310920254466409d818a011418b809d00e603040ea801b000a180c1d683870a7200741d08859036a06ca062c045062e01cc00e801b018207544778859036a184c47c40c1803a006c46a40bb803a006c29c83a0813b01cc022831700360014301809d003a006c2af890c813b006c00e890110b2025607d8de680e7033c022c01b00890196166833c808b011442e804500e6019404e883f10c602542fe4065800a01cc0228603107e21c42af856f10be21ac03283e2813b011400e887280e703dc022801d10e6218c433806910d101160028603003a02ec04e80050c0601cc02280c10189002e1d9800a818b00744868859019223bc16d80c481930074002860310b20ecc0c98d7315ba231204ec09d000a180c00e80bb91422f64447409d813a02ea062c01d121a23e412d88e2813b00141d2809d018305bc050cbd9116d027600e88ef026623e2039c0050abe011603980eb00620214022809d113201dc44f404581d600c45ec88bf01d60114018408581d600c400e8901121a01dc45a40739b960fbc0024045885217c4322401d803600143288045003a10ea022c8a5003b03040508005003600742b480730b1a105c0228085018a0324002860300ee0e1c1d68195036a311c2fd8a6307b219a414b84dd059a300446b833911b5032627e88430a82211a062c4fd000a064400d889f0a82230a042c01b000a180c2c681910ad204244698077003a011444888b701fe02141a58d348183006c6e580a18036033c00280c1074a02844338861028a019a060c3a50142180c1d681b90b06194445d888f026622f2040c08110e1028600d80cf01d602840648005074a19440bf8371000a03041ec86451ae60312050c0a1022d048e46980771199045e08b86471aee136a08bc0eb026d03ee2d583e081430e9c050800481ef0e9400240eb803a0012065c42f119903160b3886281833b3c1d2858e8177180c00240ab815e032a04ac49f10d1023e057813e80cb13740324009816a128c18e83c708b20024020408580e6116446388cd043209ea038cd331a5e098c65c406b86da0212032c349055d017e56e80a7015e06e40ba8152808b011420b404b85ce117418284b904fe19e471f8bf880730b9c22e84b90cf20302015c6ad1b3e2b72011c09701f5006e00280630036001401180eb00960ecc01c83890ca200ac1738185060a017c71581730d1e16dc32383d907ae08140388b31046e158c314402b804600142108651003604a4075804b0766) (q (ReplayFast.packedGroup 6 0x23c57d401d800a2a9459d8a03165a2bec002807d006e2cfc2b4806316460a0400e82ef166a00e43368b16805b00ac06980688057001406e8037009e00ac5b680d3145e00140eb8569006e2bb4585818f02ea029c56e84fd0b720df42eb8bef031500ae00280dd01a63acc296804f0056257400289e915d615a4573804b15962b742db85ab005a194401c8063008900b60028a410cc200b2025c00515ce2bac2b48ae900a229043288063009601160aa8ae3008a2b7a028c00505de0ee45658add0b7e1014016cae3005a05b40aa402b800a013c2b480dd01a614b401589ab124225ac002805f031e109c4a7402b800a034c06e804f00562e842b48eb3037e14b40288a2b16be2c240ba805316ae0a040b88a770ca200e45608b4b1b660b3c2db80e10339014e002802d00c62b040b68a7680a3001406980dd009e00ac5d08569037e14b40298059077201940978651007202040ba80a700be2b740478f2715622aec2dd85b9012e026c16782810b0a175c535842d031601442318100810300145828a95008a2c02032c0050ad206fc296806502ea017c0c7813109fa0df451d4065800a05c45234059800a05c44e386510301014e00281bf0a5a01640298b0302ea017c0988ab70ca2299a029c005037e14b4016806300a605d402f81311475014e002805280b3001450b802d00c60202015c00501ba00ac02c8b65144e2c1c00281bf0a5a05d402f8131157e194453a4059800a3acc0028e6d00ca28ac5af8a770ca20162032c00509ce027c1778065023e3af46f38b050b66181a032c005144227d41da85890c0d00ae00280dd005628ac5af8b5716ca00b402ccde708662b02015c00500562d540168063157e05b453a402b800a027c2738059142e00ac5814059805a018c002801f00a72a540b68a46809f001406e8037009e0274069800500b2037401b85f301ba013c02c8065010a394c0028b65144e2d745aa819700c6014c53a4085800a264c0318094809f001402c80dd006e013c4d78b71000a00dc5768005006e2db45b382ef0a5e02b41db8b6106e61012027c0dd00b2034c00283910a5a3acc0428aef13622dbc5b18b690502013a042c0051cd63acc5f68099010a38f47298e6316ca141c5834085800a0e4429689ab133a02144d24099800a2fb47598391037e14b43d4895d15d62b9c4f48ae905020bbc1c584350b5219f434785b70c1e30d41fe8c131cc6020c059809900f607ca042c2810d1a0d1202cc00501ba00dc02c8085013b2d64002803700c605c453c4085800a016406e808516b6018c1494085800a034c032808500c602740b88a76813b001406985b1148e05bc4b5805313e90256002820c810b00145ab85b116050196002895d15d62b8c57389e900c600a40298a4080b3001406e803700ca01645768b71000a00dc0698a2f16da1adc5854059800a14b40698e6b072606f4056805915de2dbc5188b63161a0ee40c7828102ea029c56e85b70b72172430085d70656062c07e810b030613740f58cb080b314b41c981bd015a2fb414a80851c7a311c1b481ed1a36000c2fd8e6300b205f42f2843702de11cc23884e10bb6039416e4085800a2bac4f48bd91595019600280dd12ba26ac4d885b112d5014e1db852f015a0e540bd82951ae61a2c6cc820b0bee39bc28183330c32014c15e80a8809f0e2c3184045877236cc140822d059e01f46e14035891604642128035177d003600280d9019e0034468886f000a075c057890900c2221c458804f006201145db84dd118204d40334045800a242445888fd09ce0e340324033800a0212006c3e5000a033c06c8061009e00c40068bb70976137447a888710de242447580f1008a19f418a889c801b001401980cf01b20184458888710de242447e88eb09ce03c433e8d73008a003444e4045809e00c42268044810b290453c834514e900ce00280d9041e00cc46f8c050a4e0bac0214033809e00cc0184083890e2dd2019c03303f1010e021815b010602c412e8d4a810709a4778408181d2271a03bc00514a603bc56b406180c20fbc03b4061809e00c428a83c707de033c06c8dfb06820bb40768061000a2274484886f11fa23d429680af077a36cc2df8405074a23aa03bc3a5008b001406c804f006222c44688909121623ac0dc8bc5072201145dd8c0880cb00140328908808b00144588045121101ce5b980e680d3001455280bf1405013e06c8005116200f4027800511820714067886f0772160a032c40b1181013e02780cf000a21bc35b88c0809f0014027806500d22ffc00281b90772160c5854069809e00141b3890a80cb001459f83671681013e06c8005113a00140b788d0809b00144844047800a22c2022c34511f900f600288d0803b00141dc80a701562cb200dc00502e2221a006cdb311e9002e5b18005803600140058065075a007401e8645032610a433488a9115a0034453403d803a00f4032868b0b8a228a002c005003a011421088b2807b007403b400b803a002c422401d80360072006c39d0712003200ec03d00e601a400e804d00ca0d2c1a4838900ca0eb4002804f008e07642d885fd036a12641ec82cd0cf6117445c40478016030402388c6809f03fc47f404d807a01a400e838900ca0d2c1d6804d11ae231c0ec81b5029d0136022803d00e601a400e804d0a5e) (ReplayFast.packedGroup 6 0x80c009403583fa0ac2013c00d0079004e00980270245004e01a80131dad00662b583c300320102017c4770cc201747194013802600bc01b80dd11c500de32a802e802700dc009803b006a21f44328039018218e404d4013802600d4470403b807600d400988e1005e01840608e5311b60354432804b006216c404d403b806a229a01cc0d9005d00de06a802e806b0374017c05101a6013c09f80d70056075c002808f037e07b42f285e71aee0d140ae840701ae0bdc02980c10b161ce2013c0dd118d00661b28f34802f0f0432d40138a7215bc026839b0026115429185270ae2151c25e81a300d60fa2009c03500da14e402680dd1c9a0364037801306520dac05b8017003202446de802705ca00bc2d080e8805f027c13c4027804e00bc6788261193d00be01b826b1935009e64e8cf3022a01c200bc539009a01b401a801306d602dc01c832901ba393406c806f0ade009c67a81870c6e196400b8ce319ce3394208803a802f33dc01b811d1935004e29c804d01ba00d472680d900de01b406a8031002e026c0138013016e03fc0538ced19d233ac0d98ce0802714e402680dd00da036400b80c7006a3934013806f0736004c16c82f907e6044a00bc56f0a7201341cd80dd006a393406c806f005e01b406a801709ea0de471083230336067c320800f1d6e112c75f4017873614c405b804301220f7c11c84030802005a017c1a1005e36ba05bc221084602da01ac06d0a7201342b78f1f05be00d42e0406d8a72013401c806c80330064065826b04c233f2065cca504be328200cccff1946098c67d40178476005c00c828a807314e402680dd0212122c06580cd0ade00e4726849902160eac6f180fd00920e6c1f483c5049200e4796806f004e00c404d811105fa197c07f411199ca047464b410b8212121406580cd0ade00e413e827f17f20aa400784ed03323442084c0cb019a15bc26640cb9c9a12bc2b880cb01ba3afa07fc9f902e226f2066c539009a0ba472680cd01fb032c75f40cd896614e42b8804c819713cc06640c781ba031c32a8892818f03744638e4d01ba08f2060c0cb01ba212a05fc281033902de2798570813705e406e88b8808f392c158403d8182026c01e804d032a011c0ba8d9702b60e5405b81eb036d026e07f8171007901e60e7812e80cb06fc0e480ea809b006c03c8569009a04bc032809b025e05cc069809501ae06240de837f004219340a184fd17c9026e0b7818e80f3006c02681110286035c0c48173021205d4097818b00f203f40b880f7015a01ec05f809b029d02fe08581a4815b04a4045808d0d3e0ac40b0409b85ee144427783f880f719e40fd822e80f305cc08480d3012a39fc0328151037201e427e8343064e193203cc0bf00ca0eec0f280ad021205d40dc81d3035606342ea85d90bae16ac2be85bd0d22020c063855700f601e4051849b02e203dc093806304de026c0e3418b825e063c0c5816d01ed062e0c780d7021205cc03180bf03160a040ec80650776127c06980951b6601f40ce85bb059a0b3c2c2808f05fe0b2a0ecc189080e002428a814f0d6614aa088c01b025e01341948110803700140ca8005007a0034060856f000a011c00d83e303be13746cd815a8037001400d41a988ca06a2088c0d70055012602481dd03b6078466440018002044434d40c5821204840628295023d07560ea809d03c602120eac1d903aa017a0f2c52f0a5a019201bc30b006d00e61e08038821b0794698810d1a31079608d81151a1d07860ee824f19ad077602481db04ca093466541db84d2099c28e404980923b4c13582551aa90746196832f1a1904ee0ec8be882730ba443d40e981d20374420402597e604e4007802482732fcc70f813b0271073e09580eb052a03820e3cc35038d073606b801c838f1a640c541c582da063a0c8c16f0321070e0b880f0806f097c6d085ee800b001401b41c1800a39aa0ddc0051d6506d60028ea6836700141a941af800a1e020d5c0051065065600288c08327001451d4191800a27620c7c0051589062e0028b58831300144d74187800a0d420c1c00515290606002896a82ff0014565417d800a2c0a0bcc005160105de0028afa82e700145854163800a2c320aec005168d056e00288fc82b3001459a4153800a2afa0a7c00516cd05360028b68829300144d54145800a2cea0a1c00516d90506002875a827f0014507413d800a248209bc005142d04d600289f4826700144f44131800a280a097c005167d04ae0028b228247001458b4121800a290208fc00515c504660028ae8822f001456b4109800a2bb2080c00515dd03fe002888681f7001452340f7800a29e2078c005138d03be0028a6e81db001453340eb800a294a074c00512710386002897a819f00144d840cb800a2622064c00513250316002895c8183001442a40bf800a2d8205dc005133902ce0028b5c8163001458240ab800a2cb2054c005156d0286002894e813b00145524099800a288204bc00515cd02560028a2e811f00145a64085800a2d02040c005146101a60028b5a80cb00145b8405f800a2b1a02cc00514f5014e0028b4e80a3001446f404f800a2b7a025c36f0d1e17dc27e82a6808b001406e8b3e80730e6c180401d800a00ac0698a03006e2cfc2968ad712f6070c59d8aa503c200b400e8a530242))) (q (ReplayFast.packedGroup 6 0x17ec00183690bca141428085070936104c30c81f7060e024a00ac10b0385002e000800b02160642005c053004e012403180a1009a00040058487015e06fc011801b03ca00847838029178a057c28285e50bce05bc05280a301ca16ac0f980a88017002c0cb805e800305dc0858131000205140538023156a00040a280df015602141dd802300a900060268085009200040ac80a102ee007c08b4001814202ac000802700c603ac002810b026203cc03b8caf05ae05ea000c12b015600ac00082f706c60c7c01380051b8a0094193833b087e149429380b508ca363c00a4025804e0014293803a800302ac013800509de042c19f8025000200b405a8041087e004400780f51c5a149403d8088805b061418c851f1d1d00ae0138005025602ac6bc832306c600ac33280b5067e10fa015cd7906c60c8c00282f708ba08646fd84df0351008e085806a8027013c0098d50803b02dc66d400d800a003432a8026801b007406c8005003a0f0c16f856d02120b3400684990a9215640cd802300563934016803302ce232c42480450b6e16ec1c981cb0b56161405e802f00ae00c42288519006900ce0b7802c805f0ee403e8281017500b600e83c30ada003424c85490336001416f81a7004600ac72680af018604244218891112e227c1c983bd050214b4017843900ae051c332802d0b6e180417680090c8600c41778898805b030c016402f8b5235cc016c0091db900ae00e82df0ada0014166802b02de210c44b827310ea0e4c1408eef01fa16bc44f860907360a7a015c1671c0208c2011c8c902de2252006c2cd0212001400e82df001a030c0118897077a0a0400480311dba00f42b34023803a0b34084800505be003405f8156801b239444a80231b6616ec2c2800d007a0024018402391ca01f444a401d804e001601182e9000a0b8400e804700720ba40158295013d00ae00e805d00460ba40c980ef01a6065c078402380560c0c174800505c2007416680d3005a0794026806500660e4406b80a1037601e401b808b005e0a54068848701de06bc02d80c500ce00841b482b702be01fc01185e4806703b4095813700d200cc0be402f87220164017800a81170e4c04a80f1005e026201bc393009a02c401780fa80570ba4170801d02120b34026802b015600dc075402b82e200aa019c63901ae0322015c2e9003a0134015800500b200cc0328bc4806f00dc095404781ee07140974039815203b40b6812a806f00dc1c8847705020e62016c2e901160dec09680e300550076046808b008e00b400e84ab0195007608482e1011a011c0a58665003a36f471a8038808f022c046801d096612fc0168e5d020a040c0078046803b035c17480ad005a002400e406b836a0704098402d8172022c04682e1021200b40568dbd016500b601680d301ae0ba417082cd013a0754050804d00d6394c71e8096805b0ba406b80a101a60b8406780ad005a0b3404e8109009a038417b831f0646147c26a40e18cca05bc0db8182819f02e406b808b011a0ba417081091b7a02cc607802c8167042406580ff097a02ca05cc10905c20234259814b0cca033c6de8dcd089202b400780f9095900a60c180b10052058a059c6650071027604e8085015604ac05c8130812f02cc0a6406b804e027c013804d037e00ac080811901a604cc1c6817f178a3aac23780970052055431c812100c6047c06880570562322428d402b8056009a030c0611a9e01ac66d4019803211a4092402b81ae0284004810b005605dc0988159028a3af408b40cf896e00e204fc0d701410186030808f0026350a035c06b1ab5010e0218d4f1ac6027c66d40438086352404d8cc48087010c0098cd4806f056401b812a817700f416140a1814203840138005031206fc0c080bb0d2e17b46ea40bb81c2009c0028189037e02ec085813d077a044c06781d7022203a42aa849900c6042422e8bad07e2131a050c0e1004e00140c481bf021604f408a81490226033c050811d0bee13f41a18dbd0c99047634b85ed021604f40708027000a1b2c0c440a18176042c09e8113019e00a4050411581c2009c194802a822703840138009005504460b880e08217034c01340fd87261a1201fc03b07ce03f4085808f012235a2000c03f0001042e6678d5f009e356a039c1fd00e5042617382e3004d01866628061199d02de66f80b7198903fe233819b1b7503f666d8cdf00e2333a06fc0850a0e05da066c327082902ce0a985e10165032e1588dba818f059475f4007872e001a023c1a70336011a009c261002503061318012816f097c00940b5859e004a04fc25d0025026e13380128123095c009408f84aa004a038c253002501be128801280db0934009406b8496004a030c2470025013e1358012803315a400c404b809e012a02ec13901d5011602288d2803307a433f400980ba002432b81a7033619ac206856b0a2a006425b84b30a5631a475f405d81ba0022021c259002500263548008801b0b241ad82c48013002406f800d0013113402984070a2a15a40318009016a05a4295819b034e31a424484b3187a010a029c053013a05ac075405382e205bc0c940518a221582027c1d11a160cd46b3404b9a1235641988d5c8093035c0064043808609fc00940419c1210fa01ec22d002500ee13e8049002500e60488012806f) (q (ReplayFast.packedGroup 4 0x8940d88009003e003476540198a56199400781070032043401640199a4201c4197808f1955005e06d86650a3e012c2698017012201c424040178096005c08d8cc8802f00a40278331194d001e0058001000e3c5c00e400780160004015803a800711140634001802e00840018007003200046e085171bf5001e17b800f000d000600080038042005c00d831b0006005c01085370037005c00d800b0025006e291801b097a12dc22c8455002a00640288e8f004e009200dc0170016010a00bc01b0212002c010845d04fe005c7158022805b043c656402b9bc6132a014c029199a01c466e4029811e013c6ae401d803a358c66d806f1ab5007600e809b011e355a00ecccf00da3352009c01d002635a40608d4e804f039c0fd81ac804b01cc75f40238a461484066803a80033cdc0004007800e0002010c6bd0001005e00b8000803f1954000401b8bea000200cc3c10001005606e8000801715d4000400981aa0002002c2df0001000e01f800180060004004800a8007009c0e68001804e001400185ad0001000e0138005003200060008003004601340df81ed0bca35cc04180750bce16ac01380050092028420783fc8007042c000801b026a02040a08099004e013401181e5002a035c03180a1037604dc5d68281077606fc0f6813b1a36) (ReplayFast.packedGroup 2 0x300020424005845d180209fc70a8dc50829000e003800d000a004c3408011002a00240078087097a1994713814b096e0054001845f1d7d004e0008007001a3c5c2608060801b002c0098001000e0054018800b000a036c00b852b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22871 : (runProg 6 (evenMask 217) (s22871,get4 s22871 0) p22871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h60 h64 h76 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4600,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1712,(R Z5262 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6386,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3665⟩,⟨⟨Z329,(R (R Z4805 u8 8) u103 103),Z329,Z329⟩,⟨(R u45 Z1873 45),(R Z5511 u90 90),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,Z6660,Z2769,Z2769⟩,Z3875⟩,⟨⟨(R u20 Z944 20),(R Z4888 u8 8),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z2133,(R Z5667 u91 91),Z2133,Z2133⟩,⟨Z3012,(R Z7311 u75 75),Z3012,Z3012⟩,(R Z4142 u91 91)⟩,⟨⟨(R Z1328 u28 28),Z5148,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2329,(R (R Z5964 u68 68) u74 74),Z2329,Z2329⟩,Z3327,Z4349⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1759,(R Z5287 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R Z6447 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨(R Z483 u12 12),(R Z4825 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1962,(R Z5535 u96 96),Z1962,Z1962⟩,⟨(R Z2810 u56 56),(R (R Z6754 u68 68) u74 74),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z3982 u8 8)⟩,⟨⟨(R u29 Z1044 29),Z5068,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5719 u96 96),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7546 u108 108),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,Z4167⟩,⟨⟨(R u93 Z1487 93),(R Z5171 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z6010 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3413,(R (R Z4440 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4753 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1817 u103 103),(R Z5438 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6566 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3741⟩,⟨⟨(R Z722 u74 74),(R (R Z4844 u8 8) u91 91),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1998,Z5572,Z1998,Z1998⟩,⟨(R u120 Z2883 120),(R (R Z6841 u68 68) u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R (R Z4006 u8 8) u96 96)⟩,⟨⟨Z1138,(R Z5103 u91 91),Z1138,Z1138⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5746 u96 96),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3183,Z7735,Z3183,Z3183⟩,(R Z4207 u91 91)⟩,⟨⟨(R u29 Z1505 29),(R Z5214 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6066,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3491,(R Z4518 u96 96)⟩⟩,⟨⟨⟨Z281,(R (R Z4772 u8 8) u91 91),Z281,Z281⟩,⟨Z1833,(R Z5473 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2693 49),Z6606,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4866 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u120 Z2072 120),(R Z5616 u90 90),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2953,(R (R Z6901 u74 74) u75 75),Z2953,Z2953⟩,(R Z4031 u8 8)⟩,⟨⟨(R Z1195 u88 88),(R Z5126 u90 90),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2312 45),(R Z5830 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,(R Z7797 u108 108),Z3263,Z3263⟩,Z4246⟩,⟨⟨(R u29 Z1567 29),(R Z5237 u90 90),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),Z6156,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3596,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1733,Z5268,Z1733,Z1733⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩,⟨⟨(R Z352 u103 103),(R Z4811 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u109 Z1905 109),(R Z5516 u90 90),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),Z6674,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3879⟩,⟨⟨(R Z988 u91 91),(R Z4896 u8 8),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2150,(R Z5693 u91 91),Z2150,Z2150⟩,⟨(R Z3020 u60 60),(R Z7364 u75 75),(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4146 u96 96)⟩,⟨⟨Z1380,Z5152,Z1380,Z1380⟩,⟨(R u45 Z2333 45),(R Z5978 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339,(R Z4369 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1763,Z5297,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6535,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩,⟨⟨(R Z536 u12 12),(R (R Z4829 u8 8) u90 90),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1972,(R Z5541 u96 96),Z1972,Z1972⟩,⟨(R u120 Z2820 120),(R (R (R Z6772 u68 68) u75 75) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z3991 u8 8)⟩,⟨⟨(R u93 Z1070 93),(R Z5089 u90 90),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2189,(R (R Z5725 u96 96) u103 103),Z2189,Z2189⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7556 u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,Z4172⟩,⟨⟨(R u93 Z1491 93),Z5177,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2381,(R Z6018 u68 68),Z2381,Z2381⟩,Z3451,(R Z4449 u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4757 u8 8) u96 96),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1821,(R Z5454 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6572,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩,⟨⟨(R Z748 u16 16),(R (R Z4850 u8 8) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2002,Z5586,Z2002,Z2002⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6849 u68 68) u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,(R Z4011 u8 8)⟩,⟨⟨(R Z1143 u88 88),(R Z5107 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2243,Z5773,Z2243,Z2243⟩,⟨Z3207,(R Z7747 u64 64),Z3207,Z3207⟩,Z4217⟩,⟨⟨(R u29 Z1509 29),Z5220,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3564,(R (R Z4523 u96 96) u103 103)⟩⟩,⟨⟨⟨Z293,(R (R Z4776 u8 8) u103 103),Z293,Z293⟩,⟨Z1837,Z5479,Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z6626 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4870 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 Z2076 120),(R Z5633 u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2967 u60 60),(R Z6922 u75 75),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R Z4044 u8 8)⟩,⟨⟨(R Z1199 u88 88),(R Z5131 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2316 109),Z5846,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7822 u64 64) u108 108),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩,Z4251⟩,⟨⟨(R u93 Z1594 93),(R Z5242 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u108 108),(R Z6210 u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3616,(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4631 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1737,Z5275,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6420,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩,⟨⟨(R u1 Z408 1),(R (R Z4815 u8 8) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1934,(R Z5522 u91 91),Z1934,Z1934⟩,⟨Z2777,(R Z6700 u64 64),Z2777,Z2777⟩,Z3883⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5059,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z2157,(R (R Z5709 u96 96) u103 103),Z2157,Z2157⟩,⟨(R u124 Z3028 124),(R Z7494 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4155⟩,⟨⟨(R u29 Z1471 29),Z5158,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R Z5994 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3359,Z4403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1788,Z5306,Z1788,Z1788⟩,⟨(R u49 Z2577 49),(R Z6542 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3726⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4833 u8 8) u90 90),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1976,Z5546,Z1976,Z1976⟩,⟨(R u120 Z2868 120),(R (R Z6799 u68 68) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (R Z3997 u8 8) u90 90)⟩,⟨⟨(R u24 Z1098 24),Z5093,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2199,(R (R Z5731 u96 96) u103 103),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7599,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4186⟩,⟨⟨(R u93 Z1496 93),Z5186,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),(R (R Z6026 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456,(R (R Z4470 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4761 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1825,(R Z5458 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6580,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3765⟩,⟨⟨(R u80 Z805 80),(R (R Z4854 u8 8) u96 96),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z2032,(R (R (R Z5600 u90 90) u96 96) u103 103),Z2032,Z2032⟩,⟨(R u49 Z2907 49),(R (R Z6856 u68 68) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R (R Z4018 u8 8) u103 103)⟩,⟨⟨Z1148,Z5113,Z1148,Z1148⟩,⟨(R (R Z2267 u12 12) u60 60),Z5788,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3232 u64 64),(R Z7758 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4224 u103 103)⟩,⟨⟨(R u93 Z1536 93),(R Z5224 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2440,Z6118,Z2440,Z2440⟩,Z3570,(R Z4528 u96 96)⟩⟩,⟨⟨⟨Z298,(R Z4782 u8 8),Z298,Z298⟩,⟨Z1850,(R Z5486 u103 103),Z1850,Z1850⟩,⟨Z2742,(R Z6632 u108 108),Z2742,Z2742⟩,Z3852⟩,⟨⟨Z908,(R (R Z4876 u8 8) u103 103),Z908,Z908⟩,⟨(R u45 Z2089 45),(R Z5652 u90 90),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2978,Z6995,Z2978,Z2978⟩,Z4122⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),(R Z5138 u96 96),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u109 Z2320 109),Z5868,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3302 124),(R Z4325 u96 96)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6272 u75 75),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3633,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4648 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1752,Z5283,Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3697⟩,⟨⟨Z466,(R Z4819 u8 8),Z466,Z466⟩,⟨Z1943,(R Z5531 u91 91),Z1943,Z1943⟩,⟨Z2787,(R Z6718 u68 68),Z2787,Z2787⟩,(R Z3922 u90 90)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5063,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z2170,(R Z5715 u96 96),Z2170,Z2170⟩,⟨Z3037,Z7533,Z3037,Z3037⟩,Z4162⟩,⟨⟨(R u29 Z1483 29),(R Z5165 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),(R (R Z6002 u68 68) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3378,(R (R Z4426 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4730,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1812 u103 103),Z5422,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6550,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3733⟩,⟨⟨Z671,(R (R Z4839 u8 8) u91 91),Z671,Z671⟩,⟨Z1987,(R Z5560 u103 103),Z1987,Z1987⟩,⟨(R u120 Z2874 120),(R (R Z6811 u68 68) u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R (R Z4002 u8 8) u91 91)⟩,⟨⟨(R u24 Z1107 24),Z5097,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2211,(R Z5737 u96 96),Z2211,Z2211⟩,⟨Z3158,(R Z7622 u64 64),Z3158,Z3158⟩,Z4196⟩,⟨⟨(R u29 Z1501 29),(R Z5210 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6032,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463,(R Z4495 u91 91)⟩⟩,⟨⟨⟨Z256,(R Z4767 u8 8),Z256,Z256⟩,⟨Z1829,Z5464,Z1829,Z1829⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6599 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4860 u8 8) u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z2067,(R (R Z5606 u90 90) u96 96),Z2067,Z2067⟩,⟨(R u113 Z2939 113),(R (R Z6867 u68 68) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4024 u8 8)⟩,⟨⟨(R u24 Z1155 24),(R Z5118 u90 90),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2302 45),Z5809,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,(R Z7776 u108 108),Z3258,Z3258⟩,Z4232⟩,⟨⟨(R u29 Z1557 29),Z5230,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6146,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3578,(R Z4535 u96 96)⟩⟩,⟨⟨⟨Z315,(R (R Z4801 u8 8) u91 91),Z315,Z315⟩,⟨(R Z1867 u68 68),Z5501,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2757 u56 56),(R (R Z6652 u64 64) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3866⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z4882 u8 8) u103 103),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u109 Z2115 109),(R (R Z5656 u91 91) u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,Z7082,Z2989,Z2989⟩,Z4134⟩,⟨⟨(R u29 Z1261 29),(R Z5142 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2324 109),(R Z5956 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318,Z4336⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z5258 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641,(R Z4592 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4603,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1723,(R Z5263 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6394,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3668⟩,⟨⟨Z332,(R Z4806 u8 8),Z332,Z332⟩,⟨(R u45 Z1885 45),(R Z5512 u90 90),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2770,Z6664,Z2770,Z2770⟩,Z3876⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z4889 u8 8),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2136,(R Z5675 u91 91),Z2136,Z2136⟩,⟨Z3016,(R (R Z7313 u75 75) u108 108),Z3016,Z3016⟩,(R Z4143 u91 91)⟩,⟨⟨(R Z1329 u28 28),(R Z5149 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2330 45),(R (R Z5966 u68 68) u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3331,Z4351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4667,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1760,(R Z5290 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R Z6448 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨Z524,(R (R (R Z4826 u8 8) u90 90) u91 91),Z524,Z524⟩,⟨Z1963,(R Z5536 u96 96),Z1963,Z1963⟩,⟨(R u120 Z2815 120),(R (R (R Z6757 u68 68) u74 74) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z3983 u8 8)⟩,⟨⟨(R u29 Z1050 29),Z5071,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5720 u96 96),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7547 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,Z4168⟩,⟨⟨(R u93 Z1488 93),Z5172,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z6012 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3417,(R Z4443 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4754 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1818,(R Z5441 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6567 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨Z724,(R (R Z4847 u8 8) u91 91),Z724,Z724⟩,⟨Z1999,Z5575,Z1999,Z1999⟩,⟨(R u120 Z2887 120),(R Z6842 u68 68),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R (R Z4007 u8 8) u96 96)⟩,⟨⟨Z1140,(R Z5104 u96 96),Z1140,Z1140⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5752 u96 96),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3202,(R Z7740 u64 64),Z3202,Z3202⟩,(R Z4210 u96 96)⟩,⟨⟨(R u29 Z1506 29),Z5215,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6070,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3521,(R Z4519 u96 96)⟩⟩,⟨⟨⟨Z287,(R (R Z4773 u8 8) u96 96),Z287,Z287⟩,⟨Z1834,Z5474,Z1834,Z1834⟩,⟨(R u49 Z2694 49),Z6608,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3821⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4867 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u120 Z2073 120),(R Z5620 u90 90),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2963,(R Z6907 u74 74),Z2963,Z2963⟩,(R Z4032 u8 8)⟩,⟨⟨(R Z1196 u88 88),(R (R Z5127 u91 91) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2313 109),(R Z5831 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3291 124),(R (R Z7802 u64 64) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩,Z4247⟩,⟨⟨(R u29 Z1568 29),(R Z5238 u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),(R Z6168 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3613,(R Z4551 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1734,(R Z5269 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3677⟩,⟨⟨(R u80 Z388 80),(R Z4812 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1920 u103 103),(R Z5519 u90 90),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2774 120),Z6676,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3880⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4897 u8 8),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z2151,(R Z5700 u91 91),Z2151,Z2151⟩,⟨(R Z3021 u60 60),(R (R Z7377 u75 75) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4147 u96 96)⟩,⟨⟨(R Z1381 u28 28),Z5155,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2334 45),(R Z5980 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3351,(R Z4374 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩,⟨⟨Z618,(R (R (R Z4830 u8 8) u90 90) u103 103),Z618,Z618⟩,⟨Z1973,(R Z5543 u103 103),Z1973,Z1973⟩,⟨(R u120 Z2822 120),(R (R Z6773 u68 68) u75 75),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u93 Z1077 93),(R Z5090 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2192,(R (R Z5726 u96 96) u103 103),Z2192,Z2192⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7565 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,Z4182⟩,⟨⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z6020 u68 68),Z2382,Z2382⟩,Z3452,(R Z4451 u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4758 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1822,(R Z5455 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6574 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩,⟨⟨Z750,(R (R (R Z4851 u8 8) u96 96) u103 103),Z750,Z750⟩,⟨Z2003,(R (R Z5593 u90 90) u91 91),Z2003,Z2003⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6850 u68 68),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,(R Z4012 u8 8)⟩,⟨⟨(R Z1144 u88 88),Z5108,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2247,Z5774,Z2247,Z2247⟩,⟨Z3208,(R Z7748 u108 108),Z3208,Z3208⟩,Z4219⟩,⟨⟨(R u29 Z1510 29),Z5221,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2424 109),Z6086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3566,(R (R Z4524 u96 96) u103 103)⟩⟩,⟨⟨⟨Z294,(R Z4777 u8 8),Z294,Z294⟩,⟨Z1838,Z5480,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z6627 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4871 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2078 u103 103),(R Z5638 u90 90),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2968 u60 60),(R (R Z6925 u75 75) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R Z4046 u8 8)⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R Z5133 u91 91),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z2317 109),Z5852,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3296 124),Z4252⟩,⟨⟨(R u93 Z1595 93),(R Z5245 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R (R Z6231 u64 64) u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4643 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1749,(R Z5277 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z6422 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3688⟩,⟨⟨(R u1 Z415 1),(R Z4816 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1936,(R (R Z5524 u91 91) u103 103),Z1936,Z1936⟩,⟨Z2778,(R Z6707 u64 64),Z2778,Z2778⟩,Z3884⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z5060 u90 90),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z2158,(R Z5710 u96 96),Z2158,Z2158⟩,⟨(R u124 Z3030 124),Z7498,(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4156⟩,⟨⟨(R u29 Z1472 29),Z5160,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),(R Z5996 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372,Z4414⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4701,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z6544 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3727⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4836 u8 8) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1980,Z5550,Z1980,Z1980⟩,⟨(R u120 Z2869 120),(R (R Z6805 u64 64) u68 68),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z3998 u8 8) u90 90)⟩,⟨⟨(R u24 Z1099 24),(R Z5094 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2205,(R Z5732 u96 96),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7612 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4187⟩,⟨⟨(R u93 Z1497 93),Z5192,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R (R Z6027 u64 64) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458,(R Z4476 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4762 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1826,(R Z5459 u96 96),Z1826,Z1826⟩,⟨(R (R Z2649 u56 56) u60 60),Z6584,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3769⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4857 u8 8) u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z2035,(R (R Z5601 u90 90) u96 96),Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R Z6857 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4019 u8 8) u103 103)⟩,⟨⟨(R u24 Z1149 24),Z5114,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5791 u103 103),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3234 u64 64),(R Z7769 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4227⟩,⟨⟨(R u29 Z1554 29),Z5226,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),Z6120,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3572,(R Z4530 u96 96)⟩⟩,⟨⟨⟨Z299,(R Z4783 u8 8),Z299,Z299⟩,⟨Z1856,(R Z5487 u103 103),Z1856,Z1856⟩,⟨Z2751,(R Z6643 u108 108),Z2751,Z2751⟩,Z3854⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z4877 u8 8) u103 103),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u45 Z2090 45),(R (R Z5653 u91 91) u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2983 124),(R Z7016 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4123⟩,⟨⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5139 u96 96),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u109 Z2321 109),(R Z5875 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u120 Z3304 120),(R Z4326 u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5250 u91 91) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6350,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3635,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1753,Z5284,Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3704⟩,⟨⟨Z476,(R Z4820 u8 8),Z476,Z476⟩,⟨Z1945,(R Z5532 u96 96),Z1945,Z1945⟩,⟨Z2801,(R Z6721 u68 68),Z2801,Z2801⟩,(R Z3978 u8 8)⟩,⟨⟨(R u20 Z1005 20),Z5064,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2179,(R Z5716 u96 96),Z2179,Z2179⟩,⟨Z3042,Z7537,Z3042,Z3042⟩,Z4163⟩,⟨⟨(R u93 Z1484 93),(R Z5166 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R (R Z6004 u68 68) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3382,(R (R Z4427 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4731,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1813 u103 103),Z5426,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6552,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3735⟩,⟨⟨(R Z694 u16 16),(R (R Z4840 u8 8) u91 91),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1989,(R Z5561 u103 103),Z1989,Z1989⟩,⟨(R u120 Z2877 120),(R (R Z6817 u64 64) u68 68),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R (R Z4003 u8 8) u91 91)⟩,⟨⟨(R u24 Z1108 24),Z5100,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2232,(R Z5738 u96 96),Z2232,Z2232⟩,⟨(R Z3180 u64 64),(R Z7631 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4199⟩,⟨⟨(R u29 Z1502 29),(R Z5211 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),Z6046,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3464,(R Z4507 u91 91)⟩⟩,⟨⟨⟨Z265,(R Z4769 u8 8),Z265,Z265⟩,⟨Z1830,(R Z5465 u103 103),Z1830,Z1830⟩,⟨(R u120 Z2666 120),(R Z6600 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3811⟩,⟨⟨(R u80 Z818 80),(R Z4861 u8 8),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u120 Z2068 120),(R (R Z5607 u90 90) u96 96),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2942,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2942,Z2942⟩,(R Z4026 u8 8)⟩,⟨⟨(R u24 Z1158 24),(R (R Z5119 u90 90) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2303 45),Z5810,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,(R (R Z7781 u64 64) u108 108),Z3259,Z3259⟩,Z4233⟩,⟨⟨(R u29 Z1564 29),Z5234,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6148,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3589,(R Z4536 u96 96)⟩⟩,⟨⟨⟨Z318,(R (R Z4802 u8 8) u96 96),Z318,Z318⟩,⟨(R (R Z1868 u68 68) u108 108),Z5502,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u120 Z2762 120),Z6654,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3868⟩,⟨⟨(R Z934 u90 90),(R Z4883 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z2116 109),(R (R Z5658 u91 91) u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2997 u90 90),(R (R Z7250 u74 74) u108 108),(R Z2997 u90 90),(R Z2997 u90 90)⟩,Z4135⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R Z5143 u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2325 109),(R Z5958 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3321,(R Z4338 u103 103)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z5259 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642,Z4595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4604,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1729,(R Z5266 u96 96),Z1729,Z1729⟩,⟨(R u113 Z2513 113),(R Z6398 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨Z334,(R Z4807 u8 8),Z334,Z334⟩,⟨(R u45 Z1886 45),(R (R Z5513 u90 90) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2771 120),(R Z6671 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3877⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z4892 u8 8),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2145,(R (R Z5682 u91 91) u103 103),Z2145,Z2145⟩,⟨Z3017,(R Z7318 u75 75),Z3017,Z3017⟩,(R Z4144 u91 91)⟩,⟨⟨(R Z1330 u28 28),Z5150,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2331 45),(R Z5974 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3335,Z4366⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨Z1761,(R Z5291 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6533,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3712⟩,⟨⟨Z529,(R (R (R Z4827 u8 8) u90 90) u96 96),Z529,Z529⟩,⟨Z1969,(R Z5537 u96 96),Z1969,Z1969⟩,⟨(R u120 Z2817 120),(R (R Z6758 u68 68) u74 74),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z3984 u8 8)⟩,⟨⟨(R u29 Z1051 29),Z5072,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z2187 u74 74),(R Z5723 u96 96),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7550 u108 108),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,Z4170⟩,⟨⟨(R u93 Z1489 93),Z5173,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z6014 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3422,(R Z4447 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4755 u8 8) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1819,(R Z5444 u91 91),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z6568 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨(R Z745 u16 16),(R (R Z4848 u8 8) u91 91),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z2000,Z5579,Z2000,Z2000⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6847 u64 64) u68 68),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R (R Z4008 u8 8) u96 96)⟩,⟨⟨Z1141,Z5105,Z1141,Z1141⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z5753 u103 103),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3205,(R Z7741 u108 108),Z3205,Z3205⟩,(R Z4211 u96 96)⟩,⟨⟨(R u29 Z1507 29),Z5216,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6078,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3551,(R Z4520 u96 96)⟩⟩,⟨⟨⟨Z289,(R Z4774 u8 8),Z289,Z289⟩,⟨Z1835,Z5475,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6610,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4868 u8 8) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2074,(R (R Z5626 u90 90) u103 103),Z2074,Z2074⟩,⟨Z2964,(R Z6911 u74 74),Z2964,Z2964⟩,(R Z4042 u8 8)⟩,⟨⟨(R Z1197 u88 88),(R Z5128 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2314 109),Z5838,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3292 120),(R Z7807 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩,Z4248⟩,⟨⟨(R u29 Z1569 29),(R (R Z5239 u90 90) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2477 80),(R Z6182 u74 74),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3614,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4627 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1735,Z5270,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩,⟨⟨(R u80 Z394 80),(R (R Z4813 u8 8) u90 90),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1924,(R Z5520 u90 90),Z1924,Z1924⟩,⟨(R u120 Z2775 120),(R Z6687 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3881⟩,⟨⟨(R u20 Z992 20),(R Z4903 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2152,(R Z5701 u91 91),Z2152,Z2152⟩,⟨(R Z3023 u60 60),(R Z7386 u75 75),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4151⟩,⟨⟨(R Z1382 u28 28),Z5156,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2335 45),(R Z5990 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨Z2575,Z6538,Z2575,Z2575⟩,Z3724⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4831 u8 8) u90 90),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1974,Z5544,Z1974,Z1974⟩,⟨(R Z2839 u103 103),(R Z6797 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z3994 u8 8)⟩,⟨⟨(R u93 Z1083 93),(R Z5091 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2197,(R (R Z5727 u96 96) u103 103),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7566 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4183⟩,⟨⟨(R u93 Z1493 93),Z5181,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z6022 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3454,(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4759 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1823,(R (R Z5456 u96 96) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R Z6576 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩,⟨⟨(R Z776 u75 75),(R (R Z4852 u8 8) u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z2030,(R (R Z5598 u90 90) u96 96),Z2030,Z2030⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6854 u68 68),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,(R Z4015 u8 8)⟩,⟨⟨(R Z1145 u88 88),Z5109,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨Z3209,(R Z7750 u108 108),Z3209,Z3209⟩,Z4220⟩,⟨⟨(R u93 Z1534 93),(R Z5222 u90 90),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2433 u103 103),Z6088,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3568,(R Z4526 u96 96)⟩⟩,⟨⟨⟨Z295,(R Z4778 u8 8),Z295,Z295⟩,⟨Z1845,(R Z5482 u103 103),Z1845,Z1845⟩,⟨Z2731,(R Z6628 u64 64),Z2731,Z2731⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4874 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2083,(R Z5645 u90 90),Z2083,Z2083⟩,⟨(R u124 Z2973 124),(R Z6926 u75 75),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4047 u8 8)⟩,⟨⟨(R u24 Z1203 24),(R Z5136 u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2318 109),Z5855,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u120 Z3298 120),Z4314⟩,⟨⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5246 u90 90),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2493 49),(R Z6238 u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3619,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4644 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1750,Z5278,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6426,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3689⟩,⟨⟨(R u1 Z421 1),(R Z4817 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1937,(R Z5527 u91 91),Z1937,Z1937⟩,⟨Z2780,(R Z6711 u64 64),Z2780,Z2780⟩,Z3885⟩,⟨⟨(R u20 Z999 20),(R Z5061 u91 91),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2159,(R Z5711 u96 96),Z2159,Z2159⟩,⟨(R u124 Z3031 124),(R Z7500 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4159 u103 103)⟩,⟨⟨(R u29 Z1475 29),Z5163,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),(R Z5998 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373,Z4415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4703,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1799,(R Z5418 u90 90),Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6546,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3729⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4837 u8 8) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1983,Z5552,Z1983,Z1983⟩,⟨(R u120 Z2871 120),(R Z6809 u68 68),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R (R Z3999 u8 8) u90 90)⟩,⟨⟨Z1102,Z5095,Z1102,Z1102⟩,⟨Z2209,(R Z5733 u96 96),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7617 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4188⟩,⟨⟨(R u93 Z1499 93),Z5208,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3460,(R Z4487 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4763 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1827,(R Z5462 u96 96),Z1827,Z1827⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6588,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3773⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4858 u8 8) u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z2041,(R (R Z5602 u90 90) u96 96),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4022 u8 8)⟩,⟨⟨(R u24 Z1152 24),(R (R Z5116 u90 90) u96 96),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z2297 45),Z5797,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3235 u64 64),Z7770,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4228⟩,⟨⟨(R u29 Z1555 29),(R Z5227 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),Z6130,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3574,(R Z4531 u96 96)⟩⟩,⟨⟨⟨Z300,(R Z4799 u8 8),Z300,Z300⟩,⟨(R Z1865 u108 108),Z5489,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2752,(R (R Z6650 u64 64) u108 108),Z2752,Z2752⟩,Z3857⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z4878 u8 8) u103 103),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2107,(R (R Z5654 u91 91) u96 96),Z2107,Z2107⟩,⟨(R u124 Z2984 124),(R (R Z7021 u64 64) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4124⟩,⟨⟨(R u29 Z1255 29),(R (R Z5140 u96 96) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2322 109),Z5919,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R u120 Z3307 120) 124),Z4331⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z5253 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1755,(R Z5285 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3706⟩,⟨⟨Z477,(R Z4821 u8 8),Z477,Z477⟩,⟨Z1946,(R Z5533 u96 96),Z1946,Z1946⟩,⟨Z2804,(R (R Z6724 u68 68) u108 108),Z2804,Z2804⟩,(R Z3979 u8 8)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z5065 u103 103),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z2183 u108 108),(R (R Z5717 u96 96) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3051 u91 91),Z7540,(R Z3051 u91 91),(R Z3051 u91 91)⟩,Z4164⟩,⟨⟨(R u93 Z1485 93),(R Z5167 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z6006 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3385,(R (R Z4428 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4732,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1814 u103 103),(R (R Z5432 u90 90) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6554,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3738⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4841 u8 8) u91 91) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1993,(R Z5565 u103 103),Z1993,Z1993⟩,⟨(R u120 Z2878 120),(R Z6839 u68 68),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R (R Z4004 u8 8) u91 91)⟩,⟨⟨(R u24 Z1111 24),Z5101,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2236 u108 108),(R Z5741 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3181 u64 64),Z7733,(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4203 u90 90)⟩,⟨⟨(R u29 Z1503 29),Z5212,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),Z6050,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3465,(R Z4514 u96 96)⟩⟩,⟨⟨⟨Z267,(R Z4770 u8 8),Z267,Z267⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6602 u108 108),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3813⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4862 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2069,(R Z5608 u90 90),Z2069,Z2069⟩,⟨Z2946,(R Z6872 u68 68),Z2946,Z2946⟩,(R Z4027 u8 8)⟩,⟨⟨Z1164,(R Z5122 u90 90),Z1164,Z1164⟩,⟨(R u45 Z2306 45),(R Z5818 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,Z7785,Z3260,Z3260⟩,Z4235⟩,⟨⟨(R u29 Z1565 29),(R (R Z5235 u90 90) u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6152,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3591,(R Z4546 u96 96)⟩⟩,⟨⟨⟨Z320,(R Z4803 u8 8),Z320,Z320⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5509 u90 90) u91 91),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u120 Z2763 120),Z6656,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3873⟩,⟨⟨Z936,(R Z4884 u8 8),Z936,Z936⟩,⟨(R u109 Z2121 109),(R (R Z5661 u91 91) u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z7251 u74 74),Z2999,Z2999⟩,(R Z4138 u90 90)⟩,⟨⟨Z1317,(R Z5146 u96 96),Z1317,Z1317⟩,⟨(R u109 Z2326 109),(R Z5960 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3323,(R Z4340 u103 103)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5260 u96 96) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6378,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3645,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1730,(R Z5267 u96 96),Z1730,Z1730⟩,⟨(R u113 Z2514 113),(R Z6399 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3674⟩,⟨⟨(R Z348 u103 103),(R Z4808 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1894,(R Z5514 u90 90),Z1894,Z1894⟩,⟨(R u120 Z2772 120),(R Z6672 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3878⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z4893 u8 8),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2146,(R Z5688 u91 91),Z2146,Z2146⟩,⟨Z3018,(R (R Z7319 u64 64) u75 75),Z3018,Z3018⟩,(R Z4145 u96 96)⟩,⟨⟨Z1376,Z5151,Z1376,Z1376⟩,⟨(R u45 Z2332 45),(R Z5976 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337,Z4367⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3713⟩,⟨⟨Z531,(R (R Z4828 u8 8) u90 90),Z531,Z531⟩,⟨Z1971,(R Z5540 u96 96),Z1971,Z1971⟩,⟨(R u120 Z2818 120),(R (R Z6770 u68 68) u75 75),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z3990 u8 8)⟩,⟨⟨Z1065,Z5088,Z1065,Z1065⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5724 u96 96),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7554,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,Z4171⟩,⟨⟨(R u93 Z1490 93),Z5176,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z6016 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3430,(R Z4448 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4756 u8 8) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1820,(R Z5449 u91 91),Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6570,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩,⟨⟨(R Z747 u16 16),(R (R Z4849 u8 8) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2001,Z5580,Z2001,Z2001⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6848 u68 68),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R Z4009 u8 8)⟩,⟨⟨(R Z1142 u88 88),Z5106,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2241 u75 75),Z5769,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3206,Z7742,Z3206,Z3206⟩,Z4216⟩,⟨⟨(R u29 Z1508 29),Z5217,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3563,(R (R Z4521 u96 96) u103 103)⟩⟩,⟨⟨⟨Z290,(R Z4775 u8 8),Z290,Z290⟩,⟨Z1836,Z5476,Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6620,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3824⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u120 Z2075 120),(R (R Z5627 u90 90) u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,(R Z6913 u74 74),Z2965,Z2965⟩,(R Z4043 u8 8)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5130 u91 91) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2315 109),Z5845,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3293,(R Z7821 u108 108),Z3293,Z3293⟩,Z4250⟩,⟨⟨(R u93 Z1593 93),(R Z5240 u90 90),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2481 80),(R Z6204 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3615,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4628 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1736,Z5272,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3682⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4814 u8 8) u91 91),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1928,(R (R Z5521 u91 91) u96 96),Z1928,Z1928⟩,⟨(R u120 Z2776 120),(R Z6688 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3882⟩,⟨⟨(R u20 Z993 20),Z5058,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2156,(R Z5708 u96 96),Z2156,Z2156⟩,⟨(R u124 Z3026 124),Z7492,(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4152⟩,⟨⟨(R Z1383 u28 28),(R Z5157 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2336 45),(R Z5992 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3357,(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1784,Z5305,Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6540,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3725⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4832 u8 8) u90 90),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1975,Z5545,Z1975,Z1975⟩,⟨(R u120 Z2867 120),(R Z6798 u68 68),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z3995 u8 8)⟩,⟨⟨Z1095,Z5092,Z1095,Z1095⟩,⟨Z2198,(R (R Z5730 u96 96) u103 103),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7590 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4184⟩,⟨⟨(R u93 Z1494 93),Z5185,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z6024 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3455,(R Z4467 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4760 u8 8) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1824,(R Z5457 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6578,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4853 u8 8) u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z2031,(R (R Z5599 u90 90) u96 96),Z2031,Z2031⟩,⟨(R u49 Z2895 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4016 u8 8)⟩,⟨⟨(R Z1147 u88 88),Z5110,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5782,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3211,(R (R Z7753 u64 64) u108 108),Z3211,Z3211⟩,(R Z4223 u103 103)⟩,⟨⟨(R u93 Z1535 93),(R Z5223 u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z6100 u64 64),Z2435,Z2435⟩,Z3569,(R Z4527 u96 96)⟩⟩,⟨⟨⟨Z297,(R Z4779 u8 8),Z297,Z297⟩,⟨Z1847,(R Z5483 u103 103),Z1847,Z1847⟩,⟨Z2734,(R Z6630 u108 108),Z2734,Z2734⟩,Z3849⟩,⟨⟨(R u20 Z894 20),(R Z4875 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u45 Z2084 45),(R Z5646 u90 90),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),Z6965,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4048 u8 8)⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),(R Z5137 u91 91),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R u120 Z3301 120) 124),Z4316⟩,⟨⟨Z1659,(R Z5248 u91 91),Z1659,Z1659⟩,⟨(R u49 Z2495 49),(R Z6242 u75 75),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3620,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4647 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1751,Z5280,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3690⟩,⟨⟨Z465,(R (R Z4818 u8 8) u103 103),Z465,Z465⟩,⟨Z1940,(R Z5530 u91 91),Z1940,Z1940⟩,⟨Z2785,(R (R Z6714 u68 68) u74 74),Z2785,Z2785⟩,Z3886⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z5062 u96 96),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2161,(R Z5712 u96 96),Z2161,Z2161⟩,⟨(R u124 Z3033 124),(R Z7532 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u29 Z1476 29),Z5164,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R Z6000 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375,Z4416⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1800,(R Z5420 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z6548,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3730⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4838 u8 8) u91 91) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1984,Z5554,Z1984,Z1984⟩,⟨(R u120 Z2872 120),(R Z6810 u68 68),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R (R Z4000 u8 8) u90 90)⟩,⟨⟨Z1105,Z5096,Z1105,Z1105⟩,⟨Z2210,(R Z5736 u96 96),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7620,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4194⟩,⟨⟨Z1500,(R Z5209 u90 90),Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z6030,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3462,(R Z4491 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4766 u8 8),Z247,Z247⟩,⟨Z1828,(R Z5463 u96 96),Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R Z6598 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3794⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4859 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5603 u90 90) u96 96),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2934 113),(R (R Z6863 u68 68) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4023 u8 8)⟩,⟨⟨(R u24 Z1154 24),(R Z5117 u90 90),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2299 45),Z5802,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R Z7775 u64 64),Z3237,Z3237⟩,Z4231⟩,⟨⟨(R u29 Z1556 29),Z5228,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6132,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3575,(R Z4534 u96 96)⟩⟩,⟨⟨⟨Z314,(R (R Z4800 u8 8) u90 90),Z314,Z314⟩,⟨(R (R Z1866 u68 68) u108 108),Z5494,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2754,(R (R Z6651 u64 64) u108 108),Z2754,Z2754⟩,Z3861⟩,⟨⟨(R Z932 u84 84),(R (R Z4881 u8 8) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z2110 109),(R (R (R Z5655 u91 91) u96 96) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R Z7026 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4130⟩,⟨⟨(R u29 Z1260 29),(R Z5141 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2323 109),(R Z5954 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317,Z4334⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6362,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4655,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1756,(R Z5286 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6446 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3707⟩,⟨⟨Z478,(R Z4824 u8 8),Z478,Z478⟩,⟨Z1948,(R (R Z5534 u96 96) u103 103),Z1948,Z1948⟩,⟨Z2807,(R Z6725 u68 68),Z2807,Z2807⟩,(R Z3980 u8 8)⟩,⟨⟨Z1042,Z5066,Z1042,Z1042⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5718 u96 96),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7545 u64 64),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,Z4166⟩,⟨⟨(R u93 Z1486 93),(R Z5170 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z6008 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3390,(R Z4432 u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4751 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1815,(R Z5434 u90 90),Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6556,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3739⟩,⟨⟨Z696,(R (R Z4842 u8 8) u91 91),Z696,Z696⟩,⟨Z1996,Z5567,Z1996,Z1996⟩,⟨(R u120 Z2880 120),(R Z6840 u68 68),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R (R Z4005 u8 8) u96 96)⟩,⟨⟨Z1114,(R Z5102 u90 90),Z1114,Z1114⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5745 u96 96),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R Z3182 u64 64),(R Z7734 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4204 u90 90)⟩,⟨⟨(R u29 Z1504 29),Z5213,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6062,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3467,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4771 u8 8) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1832,Z5472,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R Z6604 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩,⟨⟨(R (R u80 Z827 80) u96 96),(R Z4863 u8 8),(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u120 Z2070 120),(R Z5612 u90 90),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2952,(R (R Z6873 u64 64) u68 68),Z2952,Z2952⟩,(R Z4028 u8 8)⟩,⟨⟨Z1193,(R Z5125 u90 90),Z1193,Z1193⟩,⟨(R u45 Z2307 45),(R Z5823 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3261,(R Z7786 u64 64),Z3261,Z3261⟩,Z4236⟩,⟨⟨(R u29 Z1566 29),(R (R Z5236 u90 90) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),Z6154,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3595,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4804 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5510 u90 90) u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u120 Z2764 120),Z6658,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3874⟩,⟨⟨(R u20 Z941 20),(R Z4887 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 Z2122 109),(R (R Z5662 u91 91) u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,(R (R Z7272 u74 74) u108 108),Z3011,Z3011⟩,(R Z4139 u90 90)⟩,⟨⟨Z1327,(R Z5147 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R (R Z5962 u68 68) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325,Z4343⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z5261 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649,Z4599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22871 ok22871)
