import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s18090 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8855247897879028072492) (lf 548869) (lf 548869)) (node (lf 12953575607) (lf 972867685371740196) (lf 12953575607) (lf 12953575607)) (lf 132507057627309) (lf 1144006675268616232)) (node (node (lf 118209782210711) (lf 9372026949020989390894) (lf 118209782210711) (lf 118209782210711)) (lf 1679437) (lf 2072827) (lf 1144026466477916236)) (node (node (lf 22542605918217) (lf 117660629778496) (lf 22542605918217) (lf 22542605918217)) (lf 1810635) (lf 3408159) (lf 8265006121918684200988)) (node (node (lf 3691307031) (lf 17180876870) (lf 3691307031) (lf 3691307031)) (lf 1892547) (lf 3391869) (lf 8855337962174994251806))) (node (node (node (lf 2483134469) (lf 8265060173910305767468) (lf 2483134469) (lf 2483134469)) (node (lf 581699) (lf 107757508804676) (lf 581699) (lf 581699)) (lf 140203907735727) (lf 918829986596020270)) (node (node (lf 1302683) (lf 7896107282434980642868) (lf 1302683) (lf 1302683)) (lf 15973728458) (lf 14093884496544365527102) (lf 1144046259834699888)) (node (node (lf 15772000427) (lf 131954818023496) (lf 15772000427) (lf 15772000427)) (lf 6241755165) (lf 3522875) (lf 123155772080156)) (node (node (lf 516157) (lf 140748628738056) (lf 516157) (lf 516157)) (lf 15906676933) (lf 864780749122306076) (lf 131951999451166))) (node (node (node (lf 24740957888517) (lf 7896017207143898185774) (lf 24740957888517) (lf 24740957888517)) (node (lf 12027736542807803314182) (lf 140751984590928) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194345) (lf 918834384642531382)) (node (node (lf 1843393) (lf 138550545711156) (lf 1843393) (lf 1843393)) (lf 16443285653) (lf 141304224686273) (lf 9297870667660967264284)) (node (node (lf 16040452263) (lf 8855446079352376918102) (lf 16040452263) (lf 16040452263)) (lf 6376054815) (lf 3457357) (lf 8855211861385427648542)) (node (node (lf 1564827) (lf 1062968266563715080) (lf 1564827) (lf 1564827)) (lf 16040911015) (lf 756694358199435294) (lf 9297942731852075089960))) (node (node (node (lf 99516339626117) (lf 9298023799943902789678) (lf 99516339626117) (lf 99516339626117)) (lf 57729259970569) (lf 16980549813) (lf 1135012667535679552)) (node (node (lf 8412490009117514285188) (lf 123157516910646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1108007568553951382) (lf 3383707) (lf 95667980976156)) (node (node (lf 1974441) (lf 127553751547912) (lf 1974441) (lf 1974441)) (lf 1585320401457348688) (lf 3490145) (lf 8855247890182446678046)) (node (node (lf 12685058221) (lf 17180524558) (lf 12685058221) (lf 12685058221)) (lf 9224444023324234301610) (lf 1144001175226966046) (lf 9298122875837170237480)))) (node (node (node (node (lf 1106053) (lf 7084369473998944649260) (lf 1106053) (lf 1106053)) (node (lf 17114325175) (lf 1107975676206120996) (lf 17114325175) (lf 17114325175)) (lf 9298240007368016167116) (lf 918828887084392492)) (node (node (lf 963870386419851398) (lf 7084369478396991160372) (lf 963870386419851398) (lf 963870386419851398)) (lf 59928820162573) (lf 2072701) (lf 14362001475)) (node (node (lf 57727112241161) (lf 9371954901322555981888) (lf 57727112241161) (lf 57727112241161)) (lf 1827019) (lf 3522847) (lf 9371810766343270563868)) (node (node (lf 1107989974220161190) (lf 17181139024) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1925283) (lf 3539325) (lf 8855355976573503766558))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (node (lf 1663171) (lf 972885277557784644) (lf 1663171) (lf 1663171)) (lf 17114718439) (lf 864790095440904244)) (node (node (lf 10478164998020038606868) (lf 8855355988668131672116) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 62127843418185) (lf 9445881521099734106334) (lf 17047249022)) (node (node (lf 59926403915789) (lf 8265105227498765598796) (lf 59926403915789) (lf 59926403915789)) (lf 16980386013) (lf 3473729) (lf 138548935098396)) (node (node (lf 516147) (lf 1044942872669356040) (lf 516147) (lf 516147)) (lf 15369543845) (lf 918820090991370268) (lf 139648580960286))) (node (node (node (lf 9887797121270128132100) (lf 9371756733043346669614) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 57729259987013) (lf 17248952553) (lf 1144014371850010678)) (node (node (lf 352291) (lf 7896071254737473241142) (lf 352291) (lf 352291)) (lf 1098997070428668052) (lf 1157564759124213952) (lf 9297915703657241051164)) (node (node (lf 12953444525) (lf 9298239994716249522262) (lf 12953444525) (lf 12953444525)) (lf 17114603743) (lf 3424599) (lf 7084333437505344225310)) (node (node (lf 4362575925) (lf 140753326931976) (lf 4362575925) (lf 4362575925)) (lf 132506789404873) (lf 878307491057238046) (lf 100066832859176))) (node (node (node (lf 810733704834072708) (lf 112161863598126) (lf 810733704834072708) (lf 810733704834072708)) (lf 57730333745161) (lf 69826975031351) (lf 13423370312)) (node (node (lf 88859811084653856798556166) (lf 7896107289032050409536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510288969) (lf 3178765) (lf 7527082315773431414812)) (node (node (lf 12282405043) (lf 107762542051396) (lf 12282405043) (lf 12282405043)) (lf 17248821471) (lf 3408241) (lf 7084369466302363254814)) (node (node (lf 16980091053) (lf 140747421122580) (lf 16980091053) (lf 16980091053)) (lf 68727060930605) (lf 810740302842593320) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 9371765739143089799212) (lf 1335431) (lf 1335431)) (node (lf 1581121) (lf 1153051257985663012) (lf 1581121) (lf 1581121)) (lf 9298240007367613317292) (lf 1008913530458210348)) (node (node (lf 729111) (lf 7379562419573154644020) (lf 729111) (lf 729111)) (lf 1062970472097464516) (lf 141304224653501) (lf 1144031961552699459)) (node (node (lf 7046766601) (lf 138551351017536) (lf 7046766601) (lf 7046766601)) (lf 2056395) (lf 3162407) (lf 8855355975473992138780)) (node (node (lf 9076653868811560468630) (lf 140747420631048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693605) (lf 3506559) (lf 8265105202209998159902))) (node (node (node (lf 1543626759) (lf 9298167914032467279916) (lf 1543626759) (lf 1543626759)) (node (lf 11953940559313576148996) (lf 1153049061109858372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1974385) (lf 963869282075697204)) (node (node (lf 10551960982613777399830) (lf 8855401024664405458996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1761491) (lf 9408965512754617893054) (lf 6420178592157042720796)) (node (node (lf 11068532865973856010252) (lf 123158993305676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 16980353229) (lf 3178821) (lf 7084306415907579953182)) (node (node (lf 417835) (lf 127550328717320) (lf 417835) (lf 417835)) (lf 7449927751) (lf 1080953531236483100) (lf 8855211866882985787432))) (node (node (node (lf 1215997189164187654) (lf 100067235512366) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 44535120453641) (lf 9224480056519836713138) (lf 918839882200670272)) (node (node (lf 1400995) (lf 9298023804341949300790) (lf 1400995) (lf 1400995)) (lf 65426780905495) (lf 3162371) (lf 7895981168451274506268)) (node (node (lf 1581231) (lf 9372081014206750490710) (lf 1581231) (lf 1581231)) (lf 2089183) (lf 3391835) (lf 8855220868584682405918)) (node (node (lf 4094074909) (lf 140748628738060) (lf 4094074909) (lf 4094074909)) (lf 8855486620552901755048) (lf 963857187447791646) (lf 8855301938875533361192))) (node (node (node (lf 5838725143) (lf 117659421818926) (lf 5838725143) (lf 5838725143)) (lf 15571026121) (lf 140204310323415) (lf 1080976071694614604)) (node (node (lf 127005875314855) (lf 7896125303430559924288) (lf 127005875314855) (lf 127005875314855)) (lf 15101272265) (lf 3326231) (lf 9371756723147742019612)) (node (node (lf 64324987297813) (lf 1130522266879852612) (lf 64324987297813) (lf 64324987297813)) (lf 1153045214564942040) (lf 3162487) (lf 7527136360068471586846)) (node (node (lf 4362592303) (lf 1153040261929697302) (lf 4362592303) (lf 4362592303)) (lf 132507057873101) (lf 918826693899681832) (lf 6715398563727063498796)))) (node (node (node (node (lf 1409359877) (lf 8855301941074556616748) (lf 1409359877) (lf 1409359877)) (node (lf 1581245) (lf 1153040263003439142) (lf 1581245) (lf 1581245)) (lf 16175194347) (lf 1144008874291871788)) (node (node (lf 1261056275651919880) (lf 8855301945472603127860) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 129757137707204) (lf 9445872513899808129212) (lf 1135030262339436640)) (node (node (lf 1400875) (lf 8855401035659521736776) (lf 1400875) (lf 1400875)) (lf 6510321741) (lf 3457325) (lf 8855401011470265925660)) (node (node (lf 450601) (lf 1062939679260966920) (lf 450601) (lf 450601)) (lf 16443580645) (lf 756694358065217564) (lf 9371909846634584522782))) (node (node (node (lf 4899282953) (lf 139649520484396) (lf 4899282953) (lf 4899282953)) (node (lf 13490495621) (lf 17180524614) (lf 13490495621) (lf 13490495621)) (lf 1657386792527921232) (lf 1144013269854871604)) (node (node (lf 1581215) (lf 123157382692916) (lf 1581215) (lf 1581215)) (lf 16443449541) (lf 141304358904033) (lf 7895918118056491204636)) (node (node (lf 1062952877763674276) (lf 9298239989218691383372) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510338135) (lf 3227975) (lf 6420241643651337650206)) (node (node (lf 1548459) (lf 127550328799240) (lf 1548459) (lf 1548459)) (lf 16040927463) (lf 1134992876326379548) (lf 7895990182247599030312))) (node (node (node (lf 1946329107) (lf 7896071250339426730030) (lf 1946329107) (lf 1946329107)) (lf 48933703852101) (lf 139104664576181) (lf 1008911876090257472)) (node (node (lf 88255274378863047984037892) (lf 8265105215404137693238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 135804116164759) (lf 3449251) (lf 7084333436405832597532)) (node (node (lf 16174653609) (lf 139653010145376) (lf 16174653609) (lf 16174653609)) (lf 53332690018385) (lf 3375457) (lf 6715425577628246376478)) (node (node (lf 8389107741) (lf 140753326931980) (lf 8389107741) (lf 8389107741)) (lf 16040960235) (lf 10603749406) (lf 112161460944936))) (node (node (node (lf 100615985488019) (lf 123156980039726) (lf 100615985488019) (lf 100615985488019)) (lf 15772262603) (lf 1144050111280365782) (lf 13691805772)) (node (node (lf 8486285992611741450374) (lf 9298077853035035983936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 778315) (lf 3473693) (lf 100066027552796)) (node (node (lf 1098977826827436180) (lf 16844980294) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892581) (lf 3449251) (lf 105563719991326)) (node (node (lf 8523341879) (lf 1153012775078117412) (lf 8523341879) (lf 8523341879)) (lf 132507057823949) (lf 1008913530189774888) (lf 9371729710346070769708))))) (node (node (node (node (node (lf 548871) (lf 98967589650476) (lf 548871) (lf 548871)) (node (lf 17114341567) (lf 1044925280483409956) (lf 17114341567) (lf 17114341567)) (lf 139104127590605) (lf 783720904101576748)) (node (node (lf 963857191810515078) (lf 138550143057966) (lf 963857191810515078) (lf 963857191810515078)) (lf 59928820162629) (lf 2089211) (lf 1144026463994478659)) (node (node (lf 57727112241189) (lf 9298122889031309770816) (lf 57727112241189) (lf 57727112241189)) (lf 2056413) (lf 3440927) (lf 8855301932278463594524)) (node (node (lf 7986405399) (lf 17181925446) (lf 7986405399) (lf 7986405399)) (lf 1892515) (lf 3416479) (lf 109961766567966))) (node (node (node (lf 4630618117) (lf 112161729380396) (lf 4630618117) (lf 4630618117)) (node (lf 614467) (lf 972885277557702724) (lf 614467) (lf 614467)) (lf 16175194287) (lf 1008901984982138926)) (node (node (lf 1269907) (lf 109963242962996) (lf 1269907) (lf 1269907)) (lf 1949918) (lf 115457101795695841518534718) (lf 16912769148)) (node (node (lf 11745452171) (lf 9372026963314640552008) (lf 11745452171) (lf 11745452171)) (lf 8389369885) (lf 3350935) (lf 9298167905236374257692)) (node (node (lf 499755) (lf 107756837699592) (lf 499755) (lf 499755)) (lf 15906676901) (lf 864776894858919964) (lf 9298239963929923944478))) (node (node (node (lf 42334217674757) (lf 8855247898978539700270) (lf 42334217674757) (lf 42334217674757)) (node (lf 1646665) (lf 140753058463824) (lf 1646665) (lf 1646665)) (lf 17248952559) (lf 12215148598)) (node (node (lf 123158188507292) (lf 139650057355316) (lf 123158188507292) (lf 123158188507292)) (lf 1098999269854691524) (lf 141304224555201) (lf 9371657643955939688476)) (node (node (lf 16040583343) (lf 9298167937122211463254) (lf 16040583343) (lf 16040583343)) (lf 8523603999) (lf 3490125) (lf 94568603549726)) (node (node (lf 1466539) (lf 140751984590856) (lf 1466539) (lf 1466539)) (lf 16577781927) (lf 783715955963707422) (lf 7527082322370501181480))) (node (node (node (lf 10537312389) (lf 9371810776238875213870) (lf 10537312389) (lf 10537312389)) (lf 57730333810761) (lf 16443547829) (lf 1144019866924638272)) (node (node (lf 8412526040113556504708) (lf 131953610063926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1777753) (lf 3178761) (lf 9297942725255005323292)) (node (node (lf 1974465) (lf 17181138952) (lf 1974465) (lf 1974465)) (lf 1585320401457315920) (lf 3514795) (lf 98966650126366)) (node (node (lf 12685058205) (lf 140751984590862) (lf 12685058205) (lf 12685058205)) (lf 1941613) (lf 1144021518340046878) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 7896026213243641315372) (lf 1204357) (lf 1204357)) (node (lf 12819226783) (lf 1153040262869221412) (lf 12819226783) (lf 12819226783)) (lf 9298240007368016167084) (lf 918841537910636588)) (node (node (lf 188437) (lf 7527091336166825705524) (lf 188437) (lf 188437)) (lf 59928551661581) (lf 14020088513050675216444) (lf 14362894422)) (node (node (lf 2751766537) (lf 131954281152576) (lf 2751766537) (lf 2751766537)) (lf 2056415) (lf 3195173) (lf 109961632350236)) (node (node (lf 1107989974220161174) (lf 17181925456) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1990851) (lf 3359103) (lf 112160789856286))) (node (node (node (lf 1006706695) (lf 9371909854331165917228) (lf 1006706695) (lf 1006706695)) (node (lf 1728707) (lf 1044942872669454404) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 918833290969448500)) (node (node (lf 10478164998020038606860) (lf 112162266251316) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 62128917192781) (lf 9445881521099734106302) (lf 1144052852273938499)) (node (node (lf 11068532865973856059428) (lf 117661435084876) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1810637) (lf 3506497) (lf 139648446742556)) (node (node (lf 516139) (lf 140750642249736) (lf 516139) (lf 516139)) (lf 1892455) (lf 963856087936163868) (lf 7084324435803647606824))) (node (node (node (lf 25840603750411) (lf 7084369475098456277038) (lf 25840603750411) (lf 25840603750411)) (lf 40136939708425) (lf 1153054011731837160) (lf 1144014369366499382)) (node (node (lf 417827) (lf 8265006136212335362102) (lf 417827) (lf 417827)) (lf 1098999269451923604) (lf 9482770506746634698944) (lf 6420241642551826022428)) (node (node (lf 1433773) (lf 9372026971011221946454) (lf 1433773) (lf 1433773)) (lf 1827031) (lf 3490135) (lf 7527055295275178770462)) (node (node (lf 4362575917) (lf 140753461166088) (lf 4362575917) (lf 4362575917)) (lf 128108474212521) (lf 900806791725080606) (lf 7527136365566029725736))) (node (node (node (lf 1237015) (lf 9298077843139431333934) (lf 1237015) (lf 1237015)) (lf 127557845983428) (lf 13798700558169410289718) (lf 963882476215304259)) (node (node (lf 88859811120682653817520134) (lf 8265042170506912530496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15101272279) (lf 3244301) (lf 7896017197248293535772)) (node (node (lf 16308936883) (lf 138001863278660) (lf 16308936883) (lf 16308936883)) (lf 15101305049) (lf 3457393) (lf 8264961087021922041886)) (node (node (lf 16980091037) (lf 1153040261795479572) (lf 16980091037) (lf 16980091037)) (lf 62129722466349) (lf 819747502097350696) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 7527136367765052981292) (lf 1335443) (lf 1335443)) (node (lf 175926223028284) (lf 1153052357497307172) (lf 175926223028284) (lf 175926223028284)) (lf 1957999) (lf 1080958479508570156)) (node (node (lf 172041) (lf 7527136372163099492404) (lf 172041) (lf 172041)) (lf 120960038027460) (lf 9445872513900345131228) (lf 1144031966183538774)) (node (node (lf 11342766245) (lf 139650862661696) (lf 11342766245) (lf 11342766245)) (lf 1663131) (lf 3227943) (lf 112160655638556)) (node (node (lf 4362526773) (lf 747687700647411720) (lf 4362526773) (lf 4362526773)) (lf 7852564549) (lf 3539327) (lf 8855401012569777553438))) (node (node (node (lf 2617368583) (lf 131952938975276) (lf 2617368583) (lf 2617368583)) (node (lf 11953940561512599404548) (lf 1153051260133146692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129856946257) (lf 12080144436)) (node (node (lf 10551960982613777399822) (lf 117659824472116) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1990867) (lf 141304359002353) (lf 6641539521041959993372)) (node (node (lf 11611234469) (lf 9298167931624653324364) (lf 11611234469) (lf 11611234469)) (lf 14832738461) (lf 3195205) (lf 8855193846986918133790)) (node (node (lf 94905178124558540946620442) (lf 129749620408328) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7449927719) (lf 1080949679992627228) (lf 94569274638376))) (node (node (node (lf 1543675923) (lf 9297978763947629002798) (lf 1543675923) (lf 1543675923)) (lf 57730333745223) (lf 2007157) (lf 963875879145439267)) (node (node (lf 1466531) (lf 109963377180726) (lf 1466531) (lf 1466531)) (lf 103366625961301253300994070) (lf 3227907) (lf 94568469331996)) (node (node (lf 16174817455) (lf 131956428636256) (lf 16174817455) (lf 16174817455)) (lf 1826975) (lf 3490139) (lf 95668115193886)) (node (node (lf 8389107765) (lf 140750642249740) (lf 8389107765) (lf 8389107765)) (lf 1049465172316979368) (lf 1008895937332641822) (lf 105564391079976))) (node (node (node (lf 5838921751) (lf 9298122879135705120814) (lf 5838921751) (lf 5838921751)) (lf 127557845983428) (lf 140204310323383) (lf 1080976073842098252)) (node (node (lf 100617059360903) (lf 8265060184905422045248) (lf 100617059360903) (lf 100617059360903)) (lf 123159866687688) (lf 3424537) (lf 7084369465202851627036)) (node (node (lf 846776247694688404) (lf 140750642962500) (lf 846776247694688404) (lf 846776247694688404)) (lf 827459) (lf 3211639) (lf 7896071241543333707806)) (node (node (lf 4362592287) (lf 747687703466000420) (lf 4362592287) (lf 4362592287)) (lf 132507057873069) (lf 918841537642201128) (lf 7895990184446622285868)))) (node (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (node (lf 17248559293) (lf 1153049059096592422) (lf 17248559293) (lf 17248559293)) (lf 140203907735783) (lf 864786796906020910)) (node (node (lf 237595) (lf 105565196386356) (lf 237595) (lf 237595)) (lf 15973728458) (lf 9335178535360133824700) (lf 16107044931)) (node (node (lf 3154485291) (lf 117661166649416) (lf 3154485291) (lf 3154485291)) (lf 8389402717) (lf 3359023) (lf 117658213859356)) (node (node (lf 532533) (lf 140748494503944) (lf 532533) (lf 532533)) (lf 15638241477) (lf 774708756574732316) (lf 123155906297886))) (node (node (node (lf 9740205152082650513412) (lf 9372080991117006307372) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15369609413) (lf 1044953867785797702) (lf 15369609413) (lf 15369609413)) (lf 132507192107241) (lf 864791188308672547)) (node (node (lf 1843359) (lf 131953475846196) (lf 1843359) (lf 1843359)) (lf 14564237461) (lf 141304358904001) (lf 8264852999531353325596)) (node (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (lf 8523620447) (lf 3293511) (lf 7084324430306089467934)) (node (node (lf 1548443) (lf 129749620490248) (lf 1548443) (lf 1548443)) (lf 16577798375) (lf 1144003926019784732) (lf 8264925063722461151272))) (node (node (node (lf 3557007381) (lf 8265006131814288850990) (lf 3557007381) (lf 3557007381)) (lf 57729796874309) (lf 16443662517) (lf 1080969474624847936)) (node (node (lf 99517413531813) (lf 8855401025763917086774) (lf 99517413531813) (lf 99517413531813)) (lf 1108007568621101266) (lf 3482023) (lf 7527055294175667142684)) (node (node (lf 1581229) (lf 138554572243056) (lf 1581229) (lf 1581229)) (lf 12986944728738600517712) (lf 3408225) (lf 7084360459103108497438)) (node (node (lf 12953559221) (lf 90165322481678) (lf 12953559221) (lf 12953559221)) (lf 15906726091) (lf 13087522846) (lf 9298077839840896450600))) (node (node (node (lf 118208171532435) (lf 9298167915131978907694) (lf 118208171532435) (lf 118208171532435)) (lf 13758980235) (lf 1144050111280365750) (lf 1135019267223158860)) (node (node (lf 8486322021408760414342) (lf 9371864829330008408128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 104576584825608356753915930) (lf 3490077) (lf 9371765730346996776988)) (node (node (lf 9002857884217955877012) (lf 118757658394694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925349) (lf 3187075) (lf 9298023791147809767454)) (node (node (lf 4228243487) (lf 882795692287361060) (lf 4228243487) (lf 4228243487)) (lf 132507057823917) (lf 1080956280485314600) (lf 6715425585324827770924))))) (node (node (node (node (node (lf 548883) (lf 9297969755648862617644) (lf 548883) (lf 548883)) (node (lf 12819292335) (lf 1071946878650286116) (lf 12819292335) (lf 12819292335)) (lf 139104127590573) (lf 864785697394393132)) (node (node (lf 963870386419851410) (lf 139649654702126) (lf 963870386419851410) (lf 963870386419851410)) (lf 44535388872717) (lf 2056435) (lf 1144026468625399884)) (node (node (lf 2751782921) (lf 9371909865326282195008) (lf 2751782921) (lf 2751782921)) (lf 1810587) (lf 3473695) (lf 105563585773596)) (node (node (lf 135801968320663) (lf 118757658394704) (lf 135801968320663) (lf 135801968320663)) (lf 1990891) (lf 3473789) (lf 7896125284738862252062))) (node (node (node (lf 11074183301) (lf 8265105209906579554348) (lf 11074183301) (lf 11074183301)) (node (lf 680003) (lf 1044942872669372484) (lf 680003) (lf 680003)) (lf 17114718443) (lf 1144009973803499566)) (node (node (lf 1269899) (lf 9371846808334429126708) (lf 1269899) (lf 1269899)) (lf 15973728458) (lf 141304358953199) (lf 16912449603)) (node (node (lf 15772016811) (lf 138551887888456) (lf 15772016811) (lf 15772016811)) (lf 1843421) (lf 3375425) (lf 9371954881531346681884)) (node (node (lf 499739) (lf 107757508788232) (lf 499739) (lf 499739)) (lf 16443547845) (lf 900805692213452828) (lf 9372026940224896368670))) (node (node (node (lf 42334217805837) (lf 98967723868206) (lf 42334217805837) (lf 42334217805837)) (node (lf 44535120453701) (lf 140753326932048) (lf 44535120453701) (lf 44535120453701)) (lf 16175177961) (lf 12214362166)) (node (node (lf 303139) (lf 9372080995515052818484) (lf 303139) (lf 303139)) (lf 990910679371776148) (lf 1157564759124345056) (lf 8855193845887406506012)) (node (node (lf 1071961176664260774) (lf 9371954913417183887446) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101321431) (lf 3195219) (lf 9297933719155262193694)) (node (node (lf 1466523) (lf 1062977062656868360) (lf 1466523) (lf 1466523)) (lf 1908841) (lf 819744752982736926) (lf 98967321215016))) (node (node (node (lf 12147990677) (lf 109962840309806) (lf 12147990677) (lf 12147990677)) (lf 48933703852041) (lf 1135041812513980596) (lf 1144021520621748288)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 6510288983) (lf 3211529) (lf 9371729701549977747484)) (node (node (lf 1080969475363537064) (lf 107762541969476) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 1585320401323098192) (lf 3539297) (lf 9297969747952281223198)) (node (node (lf 16980091061) (lf 140753326931982) (lf 16980091061) (lf 16980091061)) (lf 62129722662957) (lf 774711505823563816) (lf 131952670539816)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (node (lf 17114325167) (lf 8707908128071660404772) (lf 17114325167) (lf 17114325167)) (lf 8855504637150434525356) (lf 1008900880973791267)) (node (node (lf 5972877333) (lf 100067638165556) (lf 5972877333) (lf 5972877333)) (lf 100344827939109294114947140) (lf 14020088513050138345532) (lf 1135024762163740739)) (node (node (lf 7046766629) (lf 9298239982621621616704) (lf 7046766629) (lf 7046766629)) (lf 1826971) (lf 3227941) (lf 7896125283639350624284)) (node (node (lf 1107986125593821334) (lf 17179967496) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990819) (lf 3383707) (lf 9298077834343338311710))) (node (node (node (lf 2617319431) (lf 8855446056262632734764) (lf 2617319431) (lf 2617319431)) (node (lf 1613893) (lf 140750642348100) (lf 1613893) (lf 1613893)) (lf 17114718383) (lf 918833285130903604)) (node (node (lf 990895282651873428) (lf 9298077846437966217268) (lf 990895282651873428) (lf 990895282651873428)) (lf 62128917192777) (lf 9445881521099733975230) (lf 1144052856904466556)) (node (node (lf 11068532857727317475340) (lf 9371909871923351961676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 2072797) (lf 3522881) (lf 9372080982320913285148)) (node (node (lf 516123) (lf 5369282568) (lf 516123) (lf 516123)) (lf 7047274567) (lf 1008895937198424092) (lf 7527046293573482151976))) (node (node (node (lf 25840603750407) (lf 7896026214343152943150) (lf 25840603750407) (lf 25840603750407)) (lf 48933703852103) (lf 7986896979) (lf 918839882200645667)) (node (node (lf 1351843) (lf 8855301946572114755638) (lf 1351843) (lf 1351843)) (lf 1098999269854576788) (lf 1157564758318907584) (lf 7084324429206577840156)) (node (node (lf 12953444521) (lf 138552827412566) (lf 12953444521) (lf 12953444521)) (lf 17114587351) (lf 3539287) (lf 7895990176750040891422)) (node (node (lf 4362575901) (lf 90165322481676) (lf 4362575901) (lf 4362575901)) (lf 1080992019110461640) (lf 918821190502998046) (lf 7896071247040891846696))) (node (node (node (lf 2080563219) (lf 8265105211006091182126) (lf 2080563219) (lf 2080563219)) (lf 14497161412) (lf 140204310421719) (lf 963882483530252364)) (node (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14564384969) (lf 3162383) (lf 98966515908636)) (node (node (lf 16308953267) (lf 972885277557686299) (lf 16308953267) (lf 16308953267)) (lf 17248821469) (lf 3482023) (lf 100066161770526)) (node (node (lf 1564735) (lf 738672807629848598) (lf 1564735) (lf 1564735)) (lf 68726792233005) (lf 864783498371137576) (lf 9372080988917983051816)))) (node (node (node (node (lf 7158066364012550996100) (lf 7896071249239915102252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581247) (lf 140748629082150) (lf 1581247) (lf 1581247)) (lf 69826572574767) (lf 11543273516)) (node (node (lf 729109) (lf 7896071253637961613364) (lf 729109) (lf 729109)) (lf 129757137707210) (lf 9445872513900345131196) (lf 15033172035)) (node (node (lf 15637749927) (lf 9372081002112122585152) (lf 15637749927) (lf 15637749927)) (lf 9224371956932425629850) (lf 3309863) (lf 9298077833243826683932)) (node (node (lf 450613) (lf 90165322481672) (lf 450613) (lf 450613)) (lf 6778560549) (lf 711654507528044572) (lf 117658348077086))) (node (node (node (lf 4765048839) (lf 9372026947921477763116) (lf 4765048839) (lf 4765048839)) (node (lf 13758963909) (lf 118753162035270) (lf 13758963909) (lf 13758963909)) (lf 1657386792662171752) (lf 1135006070465912884)) (node (node (lf 999903581552459926) (lf 9298122882434240004148) (lf 999903581552459926) (lf 999903581552459926)) (lf 16309215443) (lf 141304359002337) (lf 7084261378811794538524)) (node (node (lf 12684992677) (lf 9371954907919625748556) (lf 12684992677) (lf 12684992677)) (lf 16980353181) (lf 3342661) (lf 92369580261406)) (node (node (lf 1564861) (lf 17180442632) (lf 1564861) (lf 1564861)) (lf 7986798663) (lf 10940022812) (lf 9297933724652820332584))) (node (node (node (lf 10134659219) (lf 7379562416274619760686) (lf 10134659219) (lf 10134659219)) (lf 48933166964745) (lf 1675403390463279156) (lf 963875879145463872)) (node (node (lf 1351717) (lf 8265060179407863906358) (lf 1351717) (lf 1351717)) (lf 103367511432038939215151126) (lf 3350935) (lf 9297933718055750565916)) (node (node (lf 1974447) (lf 9298240000213807661152) (lf 1974447) (lf 1974447)) (lf 17114587295) (lf 3539291) (lf 9297942726354516951070)) (node (node (lf 4094009373) (lf 17180524556) (lf 4094009373) (lf 4094009373)) (lf 1080992019110232232) (lf 1008893184392585246) (lf 9371810772940340330536))) (node (node (node (lf 47832447049751) (lf 9371909855430677545006) (lf 47832447049751) (lf 47832447049751)) (lf 1663051) (lf 140204310192311) (lf 13690830883)) (node (node (lf 127005875364007) (lf 8855355995265201438784) (lf 127005875364007) (lf 127005875364007)) (lf 778333) (lf 3375389) (lf 7527091322972686172188)) (node (node (lf 1098981675319574692) (lf 140754334285892) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 843843) (lf 3252619) (lf 8265006123018195828766)) (node (node (lf 8523358271) (lf 8560036937906308562980) (lf 8523358271) (lf 8523358271)) (lf 139104127639757) (lf 963862690173468712) (lf 8264925065921484406828)))) (node (node (node (node (lf 4630585349) (lf 9298023798844391161900) (lf 4630585349) (lf 4630585349)) (node (lf 2105537) (lf 1153051258119880742) (lf 2105537) (lf 2105537)) (lf 16175194343) (lf 864786790463569966)) (node (node (lf 253979) (lf 9298023803242437673012) (lf 253979) (lf 253979)) (lf 1818826) (lf 14093884496544902529118) (lf 1135039058432458864)) (node (node (lf 11745468587) (lf 9371909869724328706120) (lf 11745468587) (lf 11745468587)) (lf 6510321693) (lf 3457327) (lf 9298122869240100470812)) (node (node (lf 434217) (lf 1044926379994693640) (lf 434217) (lf 434217)) (lf 15638241445) (lf 783715955829489692) (lf 9298167906335885885470))) (node (node (node (lf 1006739467) (lf 7084360467899201519662) (lf 1006739467) (lf 1006739467)) (node (lf 15369543813) (lf 140751984590918) (lf 15369543813) (lf 15369543813)) (lf 141303419363565) (lf 864791194952532022)) (node (node (lf 1581213) (lf 9298239976024551850036) (lf 1581213) (lf 1581213)) (lf 16443449493) (lf 141304358772929) (lf 8855148809891132719132)) (node (node (lf 61026049777679) (lf 139651667968076) (lf 61026049777679) (lf 61026049777679)) (lf 6510338079) (lf 3342663) (lf 7527046288075924013086)) (node (node (lf 1564851) (lf 17180524552) (lf 1564851) (lf 1564851)) (lf 15638257831) (lf 1144000075715338268) (lf 8855220874082240544808))) (node (node (node (lf 99516339626131) (lf 8855301942174068244526) (lf 99516339626131) (lf 99516339626131)) (lf 44535120437257) (lf 16980549861) (lf 12885450816)) (node (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (lf 999917878962176150) (lf 3514795) (lf 7895990175650529263644)) (node (node (lf 1974445) (lf 139654083887216) (lf 1974445) (lf 1974445)) (lf 12986944728738600517712) (lf 3440993) (lf 7527082316872943042590)) (node (node (lf 12953559213) (lf 140748494503950) (lf 12953559213) (lf 12953559213)) (lf 16040943819) (lf 1135014319085289502) (lf 8265105207707556298792))) (node (node (node (lf 100615985488007) (lf 9371954891426951331886) (lf 100615985488007) (lf 100615985488007)) (lf 1925323) (lf 1024123) (lf 1135019264605519939)) (node (node (lf 1384489) (lf 8265105220901695832128) (lf 1384489) (lf 1384489)) (lf 1827037) (lf 3522845) (lf 7527136358968959959068)) (node (node (lf 1098981675319459988) (lf 138003205521478) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1876163) (lf 3219847) (lf 9371810767442782191646)) (node (node (lf 8523341871) (lf 1153029267752779812) (lf 8523341871) (lf 8523341871)) (lf 139104396091597) (lf 11275624488) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371756731943835041836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819292319) (lf 1098968476817162276) (lf 12819292319) (lf 12819292319)) (lf 139104127393965) (lf 918828892922937388)) (node (node (lf 963870385950048390) (lf 9372080992216517935150) (lf 963870385950048390) (lf 963870385950048390)) (lf 51132727140365) (lf 2056427) (lf 1080981565829988419)) (node (node (lf 7046766631) (lf 123158187999296) (lf 7046766631) (lf 7046766631)) (lf 1827027) (lf 3490079) (lf 9298023790048298139676)) (node (node (lf 855784546461073558) (lf 138003205521488) (lf 855784546461073558) (lf 855784546461073558)) (lf 1925315) (lf 3506557) (lf 8265060166213724373022))) (node (node (node (lf 13221798021) (lf 8855401020266358947884) (lf 13221798021) (lf 13221798021)) (node (lf 1614019) (lf 140750642266180) (lf 1614019) (lf 1614019)) (lf 16040943791) (lf 819754099167117364)) (node (node (lf 1286173) (lf 7896125296833490157620) (lf 1286173) (lf 1286173)) (lf 53331750395977) (lf 141304358887615) (lf 17046683715)) (node (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 15101305037) (lf 3408193) (lf 131951865233436)) (node (node (lf 1007677) (lf 972885277557686280) (lf 1007677) (lf 1007677)) (lf 16443547813) (lf 918823944650850332) (lf 138549069316126))) (node (node (node (lf 9887797112474035109892) (lf 9297969756748374245422) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 48933166964805) (lf 140753998102608) (lf 48933166964805) (lf 48933166964805)) (lf 17248952557) (lf 1135007169977540662)) (node (node (lf 319523) (lf 7527136373262611120182) (lf 319523) (lf 319523)) (lf 1098999269854691476) (lf 1157564759124345024) (lf 92369446043676)) (node (node (lf 11745468585) (lf 131955757547606) (lf 11745468585) (lf 11745468585)) (lf 1843423) (lf 3408215) (lf 9371720695450234617886)) (node (node (lf 9224227824150015983770) (lf 140753058463752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 62129453998121) (lf 864777994370547742) (lf 9297969753449839362088))) (node (node (node (lf 12147925125) (lf 8265060175009817395246) (lf 12147925125) (lf 12147925125)) (lf 57729796874249) (lf 2023543) (lf 13422362691)) (node (node (lf 88858040197222780681601030) (lf 139650191573046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5973401673) (lf 3326217) (lf 7084360458003596869660)) (node (node (lf 1466419) (lf 138001863196740) (lf 1466419) (lf 1466419)) (lf 15101321433) (lf 3375473) (lf 9371756724247253647390)) (node (node (lf 12684992669) (lf 738671708118220820) (lf 12684992669) (lf 12684992669)) (lf 68727060930637) (lf 783718705078321192) (lf 9298239969427482083368)))) (node (node (node (node (lf 1204359) (lf 9297978762848117375020) (lf 1204359) (lf 1204359)) (node (lf 17114325151) (lf 1153049058962374692) (lf 17114325151) (lf 17114325151)) (lf 9298240007368015970476) (lf 1008900885470511148)) (node (node (lf 188425) (lf 9297978767246163886132) (lf 188425) (lf 188425)) (lf 100344827939109294114947084) (lf 141304224719085) (lf 1144031961552699427)) (node (node (lf 57727112224777) (lf 9372026958916594040896) (lf 57727112224777) (lf 57727112224777)) (lf 1728715) (lf 3326245) (lf 8265060165114212745244)) (node (node (lf 1107989974220062870) (lf 17179983880) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 8929278100447367282850) (lf 3408255) (lf 9371864810638310735902))) (node (node (node (lf 4764803079) (lf 123156845821996) (lf 4764803079) (lf 4764803079)) (node (lf 97926681079912863791333380) (lf 1153040265016705092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9372026984762366017710) (lf 918841538447507508)) (node (node (lf 1302559) (lf 8265105214304626065460) (lf 1302559) (lf 1302559)) (lf 12470512451469747699730) (lf 9445881521099197104318) (lf 6346391615862070296604)) (node (node (lf 11068532865973856059404) (lf 8855446073854818779212) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1810589) (lf 3547567) (lf 6420223629252828135454)) (node (node (lf 1007679) (lf 118753161953288) (lf 1007679) (lf 1007679)) (lf 7986864231) (lf 1008892084880957468) (lf 7895981175048344272936))) (node (node (node (lf 1215988393071165446) (lf 8855256906177794457646) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 57729796874311) (lf 16577896691) (lf 918839888039215168)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (lf 1761367) (lf 1157563658807279808) (lf 7527046286976412385308)) (node (node (lf 1433769) (lf 139652339056726) (lf 1433769) (lf 1433769)) (lf 14967038111) (lf 3359067) (lf 8264925058224903012382)) (node (node (lf 8389140541) (lf 140748494503948) (lf 8389140541) (lf 8389140541)) (lf 1080992019110461608) (lf 963859941058854942) (lf 8265006128515753967656))) (node (node (node (lf 3691241495) (lf 8855401021365870575662) (lf 3691241495) (lf 3691241495)) (lf 15570903236) (lf 140204310421687) (lf 1008918477656555596)) (node (node (lf 100617059377319) (lf 9371846814931498893376) (lf 100617059377319) (lf 100617059377319)) (lf 123709622509769) (lf 3244303) (lf 9297969746852769595420)) (node (node (lf 1482805) (lf 972885282054144068) (lf 1482805) (lf 1482805)) (lf 17248821465) (lf 3178869) (lf 7379562407478526738462)) (node (node (lf 4362592311) (lf 140747555340310) (lf 4362592311) (lf 4362592311)) (lf 139104396091627) (lf 900812295390167080) (lf 6641611587432091074604)))) (node (node (node (node (lf 872488965) (lf 8265006130714777223212) (lf 872488965) (lf 872488965)) (node (lf 17248559295) (lf 9002983976757023670310) (lf 17248559295) (lf 17248559295)) (lf 140203907735787) (lf 1135001675037114412)) (node (node (lf 729097) (lf 8265006135112823734324) (lf 729097) (lf 729097)) (lf 1062970472097464516) (lf 9445872513900345000124) (lf 15033983072)) (node (node (lf 127554691580068) (lf 112163608428616) (lf 127554691580068) (lf 127554691580068)) (lf 1810525) (lf 3391789) (lf 9371864809538799108124)) (node (node (lf 532535) (lf 1044925280483049480) (lf 532535) (lf 532535)) (lf 15906709733) (lf 878288799225069596) (lf 9298122870339612098590))) (node (node (node (lf 11208417415) (lf 138550008840236) (lf 11208417415) (lf 11208417415)) (node (lf 15369576645) (lf 127550328799302) (lf 15369576645) (lf 15369576645)) (lf 1657386792662171728) (lf 1144013269854748707)) (node (node (lf 1302685) (lf 9371909858729212428340) (lf 1302685) (lf 1302685)) (lf 14161584277) (lf 141304359002305) (lf 7526983236581629083676)) (node (node (lf 15906218149) (lf 131955086458956) (lf 15906218149) (lf 15906218149)) (lf 1826911) (lf 3162439) (lf 9297915704756752678942)) (node (node (lf 1548467) (lf 118753162035208) (lf 1548467) (lf 1548467)) (lf 6912794663) (lf 10469531676) (lf 6715398561528040243240))) (node (node (node (lf 1220629) (lf 7527136368864564609070) (lf 1220629) (lf 1220629)) (lf 57729259986953) (lf 16980549875) (lf 1008911880586788928)) (node (node (lf 29140078370853) (lf 112162400469046) (lf 29140078370853) (lf 29140078370853)) (lf 135804250415255) (lf 3416479) (lf 6715398554930970476572)) (node (node (lf 1417385) (lf 138553498501216) (lf 1417385) (lf 1417385)) (lf 1843297) (lf 3318163) (lf 9371729702649489375262)) (node (node (lf 8389107757) (lf 140751984590860) (lf 8389107757) (lf 8389107757)) (lf 1080992018976014504) (lf 1080950779504255006) (lf 109962437656616))) (node (node (node (lf 84023517546408279781031942) (lf 8855446057362144362542) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1679563) (lf 135805189939383) (lf 13690830915)) (node (node (lf 8486322024707362447522) (lf 112163071557696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 761939) (lf 3391773) (lf 7896026204447548293148)) (node (node (lf 1098981675319574676) (lf 10402529350) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 942147) (lf 3342711) (lf 8855301933377975222302)) (node (node (lf 4228309023) (lf 8707610890496253411364) (lf 4228309023) (lf 4228309023)) (lf 139104127639725) (lf 1008898686447255592) (lf 95669054717996)))) (node (node (node (node (lf 1409392645) (lf 109962706092076) (lf 1409392645) (lf 1409392645)) (node (lf 565315) (lf 1153052357631524902) (lf 565315) (lf 565315)) (lf 17114734831) (lf 918829992434565166)) (node (node (lf 1286299) (lf 9371810779537410097204) (lf 1286299) (lf 1286299)) (lf 1949898) (lf 14093884496544902398014) (lf 1135039055815114819)) (node (node (lf 11611234443) (lf 123158724870216) (lf 11611234443) (lf 11611234443)) (lf 8389369933) (lf 3359035) (lf 9371909845535072895004)) (node (node (lf 532521) (lf 1062940778772611080) (lf 532521) (lf 532521)) (lf 16443613413) (lf 819740898585133084) (lf 9371954882630858309662))) (node (node (node (lf 111062084173963) (lf 7527082325669036064814) (lf 111062084173963) (lf 111062084173963)) (node (lf 8412634141899923931268) (lf 1044953867785797712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194349) (lf 864791188510081078)) (node (node (lf 1843357) (lf 9372026952319524274228) (lf 1843357) (lf 1843357)) (lf 14832672917) (lf 141304224686305) (lf 86871887822876)) (node (node (lf 11142328850567594852390) (lf 9372081008709192351820) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 8523604055) (lf 3391821) (lf 8264916051025648255006)) (node (node (lf 1564843) (lf 1044953867785797640) (lf 1564843) (lf 1564843)) (lf 16577847527) (lf 1144021518205829148) (lf 95668786282536))) (node (node (node (lf 10537312403) (lf 105564793733166) (lf 10537312403) (lf 10537312403)) (lf 48933166948361) (lf 139104664461493) (lf 1135012670153392192)) (node (node (lf 125906229502117) (lf 9298122883533751631926) (lf 125906229502117) (lf 125906229502117)) (lf 9076798002144061571222) (lf 3547567) (lf 8264925057125391384604)) (node (node (lf 1581225) (lf 139654889193596) (lf 1581225) (lf 1581225)) (lf 1585320401457348696) (lf 3473761) (lf 7896017198347805163550)) (node (node (lf 16980123837) (lf 140750642249742) (lf 16980123837) (lf 16980123837)) (lf 16040943787) (lf 1144003926154002462) (lf 117659019165736))) (node (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (lf 1663115) (lf 1040507) (lf 1135019269370642508)) (node (node (lf 2751782949) (lf 8855401031261475225664) (lf 2751782949) (lf 2751782949)) (lf 1810643) (lf 3359007) (lf 7896071240443822080028)) (node (node (lf 1499191) (lf 17181139014) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3375485) (lf 7896107270340352737310)) (node (node (lf 8523341855) (lf 90165322760228) (lf 8523341855) (lf 8523341855)) (lf 139104396091565) (lf 1134999476013858856) (lf 7527082324569524437036))))))
set_option maxRecDepth 524288 in
private def p18090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155a2c1c125071d0c4e1868313053915f61a980b48af70b944a3457586ae030a2b8c277052115be10481c68adb154c0de456989ee292a296c54509e905f613b8a9880a30d4c10380b4800f001c02840e78a5a039a003c17d000d158e162830f052515861d082ba8a7b0d5405a427b84f600fa0c8c205032111ee142822e806b14f423d8034860f0c1c187829c8aa70bf42a94555868e10422a9c3010539154623e85688287110c0a1454f88fa2a4a24cc481153908ce24c8a8c8153026c05440b3813a02ca055c09b015503b610f82328163027405840c7818e03b2073c0c701cd03a606380e8894711fc251449f88fe127a24ec47f093914be23e8a60891711f4245448d88fa1232250c47f09411426297850889fb14bc27e44d38ac6134a2a1c5630ac1148e2b1854289cf148c27345418ada1502268c58309a114fe2c1853e8a8b16342a242af8afa0aba075c57b01d50bee2aa82fa8a8b153c17d44d38aa60bea268c55105f50abe2a282ae800f134c00340eb89a2001a01ac03501d5155e2428ab0818b0e44062453d806a2aaa29bc481150914c62418a8a88a3121422844a9890612a2256c483095912be24184ae81f3033c07c40f7819e03da056c09f0159038e06680e281c3033407043e1890e0f8224bc481092d125624084948927120424940b5814202d224dc4810935147e0ec8a56847f089c11f4185806e061217fc35105fd14561048a968a17120c54d44f1844e142a253c33114cd0eb624884ca859b0c0415042bf840a297a15dc27705290ade1ec8a48830b033c0c28a76805f0c3c1704019803226540888995003200bc13089fb04d2280415d82cd1329063e15f82b6805f27fc4ca802f075a148c273818f00750eb629e8019075a129a276c3db06290bfe2168a8085470cec541429f853e0c2415142998af613b200cc9ff00320a64500825513290a664ca89ff05320062166c09313cd06ce2c6851f03650a6612589fb0126155a07dc32b0531006600c80fa848307840bd41bd868e0dc200cc9ff132a00640de41158a4613c200cc0290a2a00dc4f980190442024c4f385370af614c4120811485930b2417f82cc81f703ec4ca453b861e0c2416d4183830611aa120c2bb057a09044fd453984ee0a82299c39b079d11ee23d853a89df0d2c18a42418726281a07dca03048203ea1dbc46b076315bc2bd8570848327fc017822101fa04144f980cf077a03e44f6813b140a276c1d882410a7215d42778051007a27321dac4f70a0108c6551853281f727fc0de80fb140503ae06383b701d503ee00c80fb14120ed45504115857608c44fd40fb94fe27cc28a83bd019e061408a80fa94ff00bc00c8a7f0075006600e801913ce0aec4fd4a7f89ce148c29e8aaa93db050453f45578576279a28ac08f13d911ee2ab8514870b0efc252847b070a10ba0dec0971401063e00d8017139906360c681bd031d05f62ba84ee80130024041417982fa06dc0bc4ab9813a11fc19d81ff093e293c0584a7186960b6a044c20d14e10216042889d03ae1ff2042c1cf0392072c402400f8112003c0424ab783e60cf45474ab5833e226a208c2770539103e208837b081d2ace09785850a3315b428c45378a6e2aaa15bc2b70629015602a808281b30e842b340c5818a008409480d88b2701940bb45218b2606cc297852088f70efc252847a95630acc2284aaf81a2047c00a4aad894a10ba550c02f15412aae1db84a7844209020a1c143094e10ba554c169038d2a9e29684e2954b0d1c14e4aa38afa1392550c221048200ec29b857b09c516061dc83ce89af160426b855b06bd08be10f822e953f031406c450d89d6143254ec461092d2a6e1aa820f095d2a3e547835e95330cac11a8292952f120c1a6847509592a5604e81f700de02c253cc1f114f1115e22e8457071d2a4e0eb83ed09192a461b08a8f842615842b1852a8933120c1018349097a12b41df81df065212641ec844e951b0d245464569863e0f9c2b44a8d890612f4545c203095d2a2616a8a8789b2140a542c3310931113e24084970932113c1cf838e95070d842508579949a1562279c57909e52a0610684b094ff033c1de811501f129f6195829494f705a40c44a79839e084a258c4830961143e19583148a170ea4013823e89ab15f428540a589aa143a01fc0a5007d13fe13b829280c7018c27f44e189fe13842ac836094ef0f0c07d40638b1a156202fc06300be005253ac32b058929ce2a5836094e3120c1a8842d095d13ae2ba84ea94df12dc49d4a6d890212622c5c4f70ab5145e2c185168a97294c2ad45498ac6152a26cc4d90a9112ae24184aa8acf0f6420543d78ace10da1eac3d506f20f5a2b5c4dd0b0d159e2c5858d0acd136e26d856a94c307545304a6b949a15fa0c8c19103860512534c0d101a6071a288c5110af614c2533c48103d2101c24d4a5788fa295a532c52709ef160c27b4a63845208ac18a4a6186460fa42464a5f82d2297608e81e1038d296e04d832301512966529852694af0c8c245452d8af6144226fc4df0a5914762b6851c8a37163428d4a5585620b1a2b4c437091a15a4529c5830b0129462c684fe949f1644283c5630a0d29362c6858a89f7084c2c5858d0a49137626e84fa9497026c18e81cd01510d9604e833d03e602c21b1c36505ea0d8a524c27d0535) (ReplayFast.packedGroup 6 0x2c22166c351071e2c2421484b0838b0bf416641b1838a155a072c1b102ce03925b9ca4d16e62a825bac19b120d2dce2098144965708245954b7186620ff415d4b1989662b621fcca9316320fe25b7c0ef032103960c480e5027d2db6219848c886b10d41878a9896d7067445c4b69864628120b8c1710a3d0b7e158846705bd2c160fb8b0496cf13dc054470f83ca1c3c24d4b65868607fc0584b6383ca1184196849a95a707fc5694b6186560a5c18782ca96172c2c4834a75820e2682497c3ed125d292613b842d0541281e1a58a488f2301cc0378790886b08d453a43fb82460fea215c4db0869109e13e84ee874f2a840ff8343140d03860b983a701c101f61d1840a80f3109c215838e802b01f403c801496bf072c109459388c2164a0c5c34303fe2944526818a874f05cc1d3817696bb119c1704207840e0622583c169160d1c3e0ba83a30e1d2d6e240896896b3130424c4b57963204ba5aac3a30acd2d4e1f189f296a307d41094a5994b2084a5a7c47509d12d3626e8590933b080c5a64993932604344ce4b4d89762c6a59cc4f90a3204b21dcc3b916712a261a08a88968f10945a34b27964e241a5a5c4b7093123860cc88e096930d4425784ad084a2c225a3c429158d2d160f0845f080a125258ac1d914b50fce1f98b15071d2d0e2168144949f07fc1a18a4f15412d0612489ac967f05a40c34b1183b22c424bdc1d9064625ea59eca4d14052cee28080b096730eec25841038206268259bc413053d01d61a081ff140601d452744a388ce128a19fc33f150929761058a5c81f3078406d816901f12c0e1978b0296530d2c104847516512cd61048b1a96670d0c54a4b31863e0a242464b2f86660aea081c99b0206271a588ca5b0a3e015c5884a77865629da596c1cf09152cae23a84b09653107c2584b27833e1f8a592c1e1160205ca591c42b053d2c86531844e82570f8c247812b01aa05d258dc41f163514de1fe85368843108458b4a4f949e02c20c5caef031602c2540c2fd15010476216811c963f121c09081c6963b236452d4b1b86a212ba4f7c32303b22c6c0544181942a06044f74b1b8ad6147a58cc51909f103e6032817280c300dc07c405d80ba018400a4b1786a214e2585c19711c1236653282128b27078c2c9482183e207cc3a741c3838606e40ba476b91b201c43b5416b82d61142387c17502ee0094070461189b614a2307c60f0c220e3a1d4c3e91041061618f83230e1d04761068b0b023a0ea40a3818502892c5613e83e085230cac11a829105852c4e19980ac9623114c0bd4b0988e62c222c1ca690b06071a587c31f0cdd2c36580817a96170d5410784b0961311bc1c74b07840e071a582c075068202c2148c30f05212c0e03280ac953b0f9c54e4b01838604e220cc419083a0e3a57fc34b05412bf60fe83d6854711fc15140e9806603a2542c1fd1509158613b8560940b07445024a5783c2295a23dc02108f50abe11282ae95f707541fc4aef86862bba501c1f914052be61a38538930b07644c24aed864e0aea1d4c35315d9009e01383a895570cd45554af783fe2944526834315de02c4233806b05bd2bd618c82ab06c10fe619083f895e71624578c4df14f12bbe0ff849e9413076419184f714a602a4504851e94070cfc5014aed841602d2575c33b06bd15862b0829295d3133c0444ae780de0d92572c339063a0d7a571c08100a12a2654480b095c30d0403880b095bf0d7c2bc849e95bb07d41eb4adb86aa083c2564ad9883e142a4c2c323015525ee05584fd0b1212324bbc2eb06e125be203853689c31384059453d841e14f24b4c32b04ee13ba4b2c96912f625dc12c896492d326144b7824d12d126161238245130929ce539848c95af0ef41e74ad5820200ea569c3430165143619181d9091901262868048845f08bc118803a83470cf40d14499865a079424c43f9808a02aa1f8c3f107f20e3a568c3a1073e0b0a567c48707bb0f7418a4acd863a2812565c07b00fe0052564c33b08fe026c18e84d0958f116422f838e958b0ce419d89049587162c1b04ac180c60d8a55fc30f06120b7a0d1c0b30263018c1af412d8262068c0964abd949a2a8420982a4805f0d2c01782a495730ac41a582ed14e20b74233806b15712aee51589b9049628da558c25d04b6271a518ca2d1356099c5184aab83d6125a546c33515190f0e1e180f6954f077c5364aa3882a2a860ff83430941282602b8a08953b0c7c2464a9b86a214c254bc3a70746126a549c11b025d2a360f58a6c8a9f0c7c2a743fb84fe00fa1f9c3fb07e60e3a545c1f5093d15262a482d494c30ca40f48349096a082453684ad095e0fdc5304a85882a1282541c16902ed2a06184829494ff29642464a77858e0c3c14a45238a460a32533c3c101ed29861df844e94bf29342504a5781b605d2524c2b105b92826229817687af10541eb84a0940f293c0594a0580b602a2147c2f9051d280e234849e8a9315242c845238a46161a500c22d0519062e03584670315005e00b802b00750ece00b803a81d30ecc00b80e888f70e5423d49ff84f20f82274c169031503a609e803b154e03a2075c0eb09d201224fdc169040a062a277c2b109dd27ce19582ba87530ea407049ed869614e24f3c0af0185276e1af84d10ab527360b48172932b0b040ba458d82da)) (q (ReplayFast.packedGroup 6 0x10321c5c381071611e416883190cf10b461af855914a229342e486a10d0a0b441558a388b93297c55085c885a31a8433286850bc61a4c1b282ab05a2291a2e4c1f50b910fe65618afa849707541fc422b84961ab2113c22704da08ac334466d95c219b233fc331081519ce0e78a9c8c5f073c547435d863a0d72305c31d039a144a2f9c31b039e2ada12bc2571349177610880c28b7f0b9403881308b2f28fc2ad458b89662cd2052c0a50b2d14d618d83190cfd0d761ae83d38b162b32052c0a50bb90e4e114829b86a20a6a1b6c1e907fe12521b5c1eb01590da60ed8a8282ef07940bb428b945a0a2c4ea43678b160d8a12fc1fd14bd09660fa8ade849702942df424986520d2425a8370848f08a4552422b848e089c11589a7135e09144db422b844e08ac128825d144508ae1138a29049628d2031c33d03ee018a052cbc9014a0924114822b04b2262c1b7836706d609144bf898306290966113825f12ca096212fc22712cd09661138bd91479092611482270456092451e836d06d2259c4b283148493089c1b7836706d625d44b98a62814b02945e4824784be089c12340a59792090c1c0837d07a6029412e824504b626d412c89b0814b0f4c12480a50d2d03b61308b40814b03f411383630ab613dc5298bd5162a261428f850d003e0e4c1f180fb01da14d405280c500322da431780db0c16058433943d3844e0f4c5168a211792090c1c0837d134a095c12c8a2a87a72f2411385f307a628942fcc26713450f4e2f9822717920f4c51345f39792089c12889ab1792093c128822713522f241e9c24307020df412cc449079909265e485f30491091e12389a3049a2692123c259048e26b2124c24307020df411383d3134a26b41248bb287a7090c1c0837d0bf2091412d83d3136117e6121838106fa089c4d1824f07a626a22f9cbc904860e041be82270bf217cc2ad825f06c60974128826707a6289212fc25f15a917ce5e4822714a62f8428683e301f600e42f945f9979200e42fc4be19792090c1c0837d044e2f445ea8a2104ae2ece1e98aba8ad715ac58a4b6197662bea339c51f08a62c5402b8489070e0df4113812708162bec4c38b610ce52f7e19185230a19262e1b7836706d626244c58a6297bb076c5ebc16914112f5627b8a53130a0a2c2864bc98cd22f5c5e48bd497b708a41a9829c97ab0bc434b4bc997ae0c8c5e4855b17a92f262a98bc897ab0b8c5ea835e97b30da41b68a6297af089c1364bd5866e2f4e114829c8d170b943454bd183b22f3e27b8a53166226122b5c56b0a190a6e20f829a979b114c5e5c05713dd2f26113822b09ee294c58a851f00ae114c1654b1d8452089c195829295ab089c13282551441261e0eb83e9063612324beca6d151a0ca40614979814e030a4b8c2f104e125ae3eb82f10fc50c4618583110539259e4b3896b12fa09144c3496b84b2091c4bc496792ce25ac126897093d7065c48549c385560f9c5394991882a0a8a289c1f3067a2a42287c2770a1d13ae2758512812f025c4e180951321025e04b809313d528f651e8b1d049a2f2251eca27147a09645e4401b80362b525e4ca2d048e28e258eca2f048a2902288c0ed0a22031a4fbc1cf1639236646c8a4a933f13dc58a4579867a0d842bc8aee85870c3c18082c281ff27dc4cc80ff133d27de085810513ed1ed61f587b4978f01bc0fb813094ab0c941758a5489db2b44204848709d90ed650283b515c12f160e783e914fe2d7a5e1c4371783136c2af44c183be130429b49ff87ea27fa5dfc40308ba126a290c47f023614845424bbd83fa2b7a0c2c31b03092b360e88acc94e70c6c5394a5f8676297c1af4bbb888e058c5cd8b6306ae13225d2c5990be217942f68ba50c012ee61728828976f2d3452546cd8a9e1b325dac33b067a0ce43cc4bb38ad6153a5d8c1f315c1015601b805485bb0d2c16e406380c60d821f9c2e9124d04861c7812107e52ebe1878301058d297e52f8558975b0cec5454bab867607d45484ba9866a126a5d3c1f505452e960fa8a649607078c5814b0781422c1a5a8c3ff16c51b8e0e78b50873b153c371439987320e740ba4ba380d60b725d0c1e5158e126a56fc33b15bd2e7e0fd8130822f03340678116973b08fc006838e9737107c14f4b9982d208240c34b9783e6084a5cac31b063a0c6438a4b9385ca0ba448d4b9191ee206c57d8704947f13dc57d49f583f6215a4cbca35147e095c4db46d5839a072c0e786d480c7018c0584993839a1b22098c33d026202c22b7c48302d215ba083c9970222041c4c94997932e03fc0858992932f27d40828996971f0c6c18c878c971b0c6c5964b8b86360c6447c4401880227ca52cc1cf14b22cb25c4c1fb03ee212a5c3c33d03e613825c2c1fb03452e0e172890094cb2bec5328b5e967301141f58b3915f51e7e0fa81f30f3d0fe602283eb07f12e060fd8ae08f23057c3c84b7f865a115c24b4a6b950a29ac54e4b6b94d612322b3c09f0acd1e465b587e28ed71e443b54567866a2c821cbc3970acd2df612b803496f70d3425746bb8136027435d4b7983ce2c4a5bacb75117125561a58af6925f027c4b4482d839e12321d4c3a9126620c41f58954875320b41f383a8905b24bc416496f83d225ba52dc1e9038d05c60b88a5a96ef08241a882cd084a12c22abc3f7080a) (ReplayFast.packedGroup 6 0x40c0a78ba48273040408180690272053c2f685f10bca16641f78a64827304041c48383085e0a7a034c06901a203340f4813880d30e241bf80d101a61024206848102b606240a581570c4e26842f385fb0bda166405081f1039a01a42e084b5042618042928a4d1545061e1c48383053e10440a1830b06a20d1c1d68a688213196c32b82ab0c9d041e2d3866e8207040407e838306fe033c06681868203040c08385d302ba055408481010c06111c30f413d819e1712081c1070ba6033c066810902060aec22081c48203041c2e98155019e03340848103131e1104080810b0279170e0f881f30b85197e30285a1008a193a311c61b0c0a197c327811b03ae0fb4559854e8c1f0e241c1837f071a195c307866f0c4626942d64107889203342e980cf020d04f606780cd13ba27e4087813d0c3d174e0b085fc8b9f0c7c4b945c5943a28544e881290512181a080c0cf019a287c50981011395111e06780cd021e11140808a1d02522742222c98d02522722087c019139e0a245084109819e033422384450207043c08189f90212283a0a2c27715f2051457f85d30b8a173c2348bac841b033c068820d168528d6241820914d1286624189a1813e079c534498f819e033408189a1131e110409e89ca860b0c6c587430386060c14534456f83c215ba50bc06b16b912a618d897285bf0d1416f43c394ce0f0c254450f942e123c50c4007806200f400342b38566143a515c1eb1751004e0098acc945313d4513c08b0151288e0e68a8e93ff0ff407d425b81422972076c25b01d906360f4818c8c870c94321443b864a185a0dcc4b303710e5e21d839693cf080453d498b86622efa2b3c481164106a6240856681cb06a4072417183a205c2090c41902410b3610482cc8cf3082433c4967862625a246cc34d130612b2351c34d08a3077c101839282db05b422842dd85620bb416e4393896e262c1c94537890224ba216c4b30a6d049617f842d024a19b2227c4b5089d192606880d30906080c0e346278902296a024cbc115e900860108049153d166e0e581cd0b3518961ca801c831b0344066818c8b6b0cec5614479839a2362232c1f503e218920a2c0cf01a205120c6c407027101a62f685fb0b8216642fb80690be106261c4838302860a7a0c3c3cf020d02060e68321015101a6155860a802713dc2ad897e802300442da86a30026189c06780d3019a11e40da8b3f031211d40c381ef03ea0fbc0408648802700441bf800d00260e34232806914a9061e19181cd0426259c52c4011831a02ec0098011010608444f3818707c1279e00980110106033c5cc86268483034c066824092cf114c293896702f111e606980cd02eb05d45e68172831b0e0c1c684790c4e033c043818c936f08444f349b5867a2a524bbc6a90a49190e1a289768c7b0c6c1af462b80ae2952314c33b0941169e2d38acd0c550dae19a836a8c4f065c32143e187c2189c0cd863c8c2f0bc40de4207840e185c30983e70c0d177e250843306c1081e103869d07d619ea103c3ed07d219c2043c0cf0022004c0698083040e021a1f7c1f303ea177a1f0c195032e18a2180c09f090207ac53441878706033c1c680d3030e06341048478837f11d417f4145840a05120dcc3ef037e12bc17e830914da06e41f041bf836a06fc536830107c126ae23886ac81df03bc53d49a7869610424d2c1f114c9049609289fe93470fb44b9499f940e0a7c0358413149d2646172835e93170f64256498388e211b41c7497f85ca2b924bac42d053d25ce0e78a7f0425259e02b899e92cb29441b246ad869a12a2227c349065212b41ec84ae846310a4212838e845f0974118402d860e29c200ec01d04ba00b411743d9877e29b41ec844e8d530d0c0ff8a4d0942104c57c46a186a209f421282a0814b02945ce4121814a048234bc0a517411a4e0528b7e80bb029402e4557814a155a00ac0a500290b3605282cc8d1702945bb4079814a01e2342c0a5168d106605284188cf302945a44583814a160a336c0a5161119a60528aca87e302941f84665814a2b1a02fc0a500bd18be0528a6089bb02945574457814a115a119c0a50465113e052844e871f02941c7424786360cec123447b8b0e137456643b3876611ec3ff83e7100111ee1f683e911510ece456880507d622f2118c47b04620eca00dc02d0035063e05d8782825b063c27f40d781ae04b2005c7c503361f4a004c00b001117e60b4818a8be729445d845e383ea0cec18d862e8ad315a42ad45db86aa0e4a2e4c1ff0a6b2b841728ac08a43080427444d786762a12262c1fd132112760378062872712dc298438b83fe2b82087c1030202043c50d4387822204344cd437d83fa1482052c0a5053d091e26b848c8453093c2fc40a5814a091c34b40a597b6176c0528b1d082608a455081ff0b22141c14e834b0d16297c18c866c814b02941c986a886cf0d9c566433796d62a82168c351082108ae0f98b5e814b029411483510539089e5e18362814b2c741148aa506fa1a5c29a8bdb044e0b8c2098229053a0cdc1a5838705a202f4052822b03fe297a168c6970a6a0d7c168855908ce293424e86650d5a17cc2f1438786fa13121c0cab114610df61c3838117a60d1c34b834b066e0bf42178bdb044e104c1be821d0d2e13341bec2e307160e1c1be8aa70292))) (q (q (ReplayFast.packedGroup 6 0xf8c148420d841a0bc412486a7041a090c261865d047e19dc10682618d5214941158615080e27ca121c20d0652185a120cae10cd508fe178899f04671a241a181ff08fe01c411880bf064216da118c09d044a088c17d850901610836106843a842f14ec57f420d8d4a085c106821986861a9a106c21704320832117c6830cd60b7c545421988fa02741128223064607642a284d109ea15fc2808b15140a122c54a84530432022c10dcb65016207cc331421980ae022c5b2863906d2192a10bc47d013a0894111820d0646085c0f982190a8a134427a8501162a022c058421985e20d040cb86890c8a0ac423a8a70842f12f432e420d817e16da0c1c1f306ee0dd42c7850115de060c058420b86460c7c2d4420787ce14320f7c3e717bd070626f86e283530894110807105a504164e38105143505de0b48176831b0ffc2598a8c8313088c11284d0830f07645394171865627bc02b8562828b06540cb889a82870cb4092400d8406077c198800c827b14ac2a18525149a07d419d831b0bbe12a209cc3e70b9d00360068392825300342284125801a1a8a090c00d11b1045e0068124821f00341184109801a260a083c00d07b1040e006844e8203003409040e9801a1a5a073c00d0d250176006805c81a700340d440d1801a155a00ac00d0029033e00682cc819b00343454079801a01e2062c00d0d0902960068418812f003433c4093801a19b2034c00d0acd017e0068668809f00341f84033801a1992015c00d00bd0086006862e803b003422b401b801a08ca00cc00d071d005e18c80628023070418684ae801b0e241bf8101020601a4008815f02ae053c00680170042103200bc0cf019a03ec00c801b0ce2193c303861f039607c410985250a36007450e80171421007608d83e5086604fc0158129133600744fe402b939e263431289d2803703ec066810f027a005c144828313a5005e4f289c913b228cc019822e801b006c008815702be01a4081810107120dfc00680cd009e103411f843b0126043c09e8097040e29144e489d902120a1c05289e50056005c4b984e303de07c407340a58d3a0aac34c409786fe013c03481010022055c1c4840d065a124c16082b9012d024e006837f009e08fc034843b020200440ab8389081a053c0af86710c9e181c30f81f10396084c09c85270cf613dc5468499020d013e0088101029e0e241c1804e803700440a7810107120e0c1bf838d0486006c052804f853e0b44217401b8022055c034810302020e241bf801b01f6008633f84fe80370e241bf80cd081a006400d8a3313be27f44e9839102520a2401e80208037033412e899b131a111414286068033275400c89e1145a291401e839502520a2c010401180d2040c080838306fe0034008801b047e0f442f7804994620e0452182611379006e0818069020217ec00880930be2033c12180d10bee0aac50a89d513c226f400d8033007a03a427284e309aa0a64062804f086e0cf402440d180d210ea049c5f1019a006415482ab0bde10ec2fb401182060404034838306fe033413b80110032266c049824304ce0f445074093953217ba008c1030202034404985f7018202fc2f68165031a0042049c10301a2179c034810107120dfc06985990126045c2ff8a790bda085410c815b0605045e068810100d212044b78165042a08641898a6881270c742f385fb0a4a149c52684f709ae180408b85ff12de05942f2821903aa1924054809312c5045e52984f70a5e2c540b8851f0bca015c2f484530481034e0818101017a2cbc05b85ed02ca0f8c2e1818d095217fa068c103020217ec034814b02a202242f285ed0c02072c0fa82130a4a149c5288a5301a617dc4c380d10bfe06242cc40d381761aa42e040d1820604042fd81510bda052c2f281cb00d2022430081f50426149c295854309ee0c745d58a4b15d60ab402b82e3086a17ba034c21d00d2045c19882770206040415d80d10bda053c069811700d20cc415d810102850346034811706620aec08080d1028707040c340d181a2053c08b806906620aec13b810101a712042488a69061a0284180838907060a8421784b50185034608b806906620aec248818d0902040c080838306fe033c068838d01a605942f2820d039618040fa82130a4a050c2c18b73014217020a1c103041a18040fa8069022e06342f281cb0426149452683890706050c1058205028a27b42f580750be9062618080b7017e08142e085f715ce17aa08bc0690206040410b821b0312052c0ab85ed0bce07c44f983e3060a286408b43058bfe17b42cc832312e5086e034837f0712040420589f2842f01a4080838906fe056c10d82170607102c18182ba80d308740344117817e132a034c0690202045c05f84ce82730c145e2411780d2040c08081170206055c2fe4117822e04e400884cb041a183a09cc5ed0cbe053c311411780d20404043c357099d01a609c84b5041a0c2c080810300d20594061853d022e04041c1837f079a0a7c252808705da00b2185c139013e07ac51a8b0307c104e60808139017e133209cc101020601a409c830b0176183c1d683ef0cb6168430d864f049618121f7c59b08ca084a1d6c525149a0fbc1d686710d02135c30f43ef8c26186426b8602875b149c27b8525149a2bec2d8859d0b76135c05d85ac8617) (ReplayFast.packedGroup 6 0x137c5cb4107802207bc19e816b00020c7404d822504461aac23e81d902120bec26981890252015c27e85870ab60b8c055851f091a0d84598845307c629dc341401183de0cf4000831d002204a41af81af034e156c09884f7144d00460dc82b1065a0b8c1068217069a086c5688121020e1ab44d58010820f041c16d4121869a06d40dd84af159e048210dc34d05620cb4240849314da11740da81bb02420f74257421782d61a9a106c1c50419060e0538183018508360b5865d096e1a9a105c209169d07160578001014e060c2ee41b9837200340f741b98d1200040f7831d025206bc2df403b85c600ea0b5c1ef0676000418e822504462b242ad847f0136276c171858f12fe1a2400281ef00020c74112822308fe026c19d89db02d613f40d08095015106b62c780048353025452541a5865a0074249416b800207bc18e809b044a088c23f833b05f5045615889548213000404d822504460832034c2b502d5004624184af002206d4034831507b629b206fc1e908e20424019840501be2c3205ac417037101de1a8820a800300040f74051869e017c05a4001800216da01dcabf15fd0016250849f0826119c10b4003894a041a000c0010006003400282e90cce2ae410d400d85ca1a22002c32f05ca1a943538689050a0494319819b0cb9000e000821b063611f404e833d03121404110809106c900060068051038a07bc00080bd08fe0c6c094823306360894111847f0676276c0d2835f0ab6294c24581ad15be0ddc1ba83730336065c1db8454800307140f78051001a000434681eb050e1744001866b017a2c4c32a8065033618c2001c47f063204a2000c001017a0142000c6a5038a07bc028800d05060a6429b833b08fe087c11282230002000c18c835b0ab2156c2a2853f051a0f8c51582c1057a25b2000c0570002000e142819b0c59000618c82a7067611fc0d48377000a000c000837506be09642ae8197033e13cc235857709ce045401d807701310a660e281ef08fe014415c82990ca10ae6240892f00a10a0e02881eb038a07bc23f828305322c4c3284299863204a41194291862225a20e2c1c503dd0a2e23a82e0850b01941b541c580a2071414286a50d4e014410d8335013e0d3424082b1024a19740cb864508ea0a2c03582e0851707cc098831912d219da143c0b700a10a16006868884870cd413041c583de071410d4221817a197210dc0b70bb1082e25684b1083e133a0f7c1830d2904a61128223013a0cf44ed4051830616bc028831b0b72120418c85a9001a259c2d54051830616bc094833b08fe089411181ef00a202e42d141ef830616bc094833b0436082c2ca405180a21652094c00d0b56060c2d782250442088c2de834d0486165404e833d050a168c09481ef0b7212dc4c089da83df16f400685ab069a0a142d18129030616bc1218595067a07ba094c1830b5e0c5c18d81290b710a160c185af0b7a090c2ca800d0b560a142d981c50b7212cc58d841f036a06e44d580e6838b0cf40e242858b7a060c2d7828506c6159426f82430b2a060c2d781f3067a120c00685ab0426069c0d4831912ce16a2142c00d0b56060c2d782ab134e16a2121c0b90b46082e00685ab15c6082a10dc47f035107be23e81a8838b0274111822508fa0c6c268855b0c7906a6112822300a302744ed400d801a01c40d4807300d601420d4c0b7001a02f403882830b8d003612181a9001a0a0c05b80bd0b8d06a600681ef0506168a08bc32d02510036110822506720b4c2a68509013a06a40588b0516ca06bc0e283190636045c2de85a30b5216e41a8800c822f02c40fd8117017a086a08bc0bd022d09861a88128822f198431f861d0ca207ac4c581168487060c2d781830486060c0d480bd0cb1090e05b85d4846702dc2e340518b2a01442cf41838182060c32e421984f20062106cb15064614b20f7c0b90b2907161128221048506f64bb822a830706f410686670cee060c3538483017617644b381c4830706f433b80bb0bb202fc2db818304c21a920e2c689046606a20c1c3430646060a0dec1ef0d3606f410c84b90692107c0e28370837b07bc34d8285064a086425f81bc8307073c111822508fe02742698587091607d4268850106ee0dcc570819b03060ec422a428581761a9c352828506861762142c31f0bb211fc1128223013a134c2c88241966e2a82119c2e70d110866175821904661a4417181a901761782119c2eb05c61a240d4823306de2b642ec423383de0b8c1758687017606a42eb421984320a12117c3a509250866175823283df0a140f782e305d606a434441ef850a02bc14080bf03dd06a61a081a9150e2ec2105c1970b3d07be0f7820b0b6e1a941248219045e11fc353422f864207340f9809d044a088c2a28a290461082e0f7867d0b520734105834304921a0a105c1f3042614945288a4d03e602c40358249045e0b3c12041ef841a07bc10581cf041a087c11182870b4a16a454e83e70552148a143c28703e60a2c1f3809d039e11f41128223052229e2143c1f3178a0a2c1f3828685232964292852708a6151427b8341015218ac335428b83e625ca143c621029618220f7c21f0446172c2e68595055207ba106c20d050b02ec2ec4171846a05c422982c315310a0e0cd85b7160618ca121c1890a8e0b4a11fc453091a)) (q (ReplayFast.packedGroup 6 0x1d0c1bf861106d1038e00b800d038e021e0cb876c802f0d3400680171716038c3a4833d06c215645288a9510961454595841f010d038e00b83570212005c5c5823303f60cf40718361009a012c2ac8a51016208e411f8b9b042d08fe19e8b8b06c2156452882390ab6294c54a88d10a9e202211cca95118d085e0938b8b067a0d842ad855914a22a54468863b119a060c10b86f316062222119c00d0ef1005e00b8b29121608cc00680170ef20d3459588f7067a104c57a855f09b60da440d4233802e071e23a823e81a726ac0da80d30185005e0068779119e23dc037801681bf0c6447b402f866a00ba006c23915c6071c11c800d0466037c05b831b04e61cac41c8b611279037e119800d0472037c05b8b9504e620ec49f89a50e5908ce0068ae30472037c05b86d517360b1c1cd852714a608cc1bb42c7816e24ec39489a5106d08ce4c38a9d1045003611c80df07060034139807795c600fe0cb88e6801b037c11c820f007e0b1c29e820f06ae01dc16b8b9b099e0a24285836d08260ba41198921001a245a163c20f058e00fa16cc17b07c62c02163c53d041e0d5c03b82d71736133c144836d05d208cc49242398472217a162cb8b11f22454383881d06760fe211cc0df171608e448981fd047b2cdc151423981be0d3c0508357041e14f403b82d905ae2e6c26788f71222242c2a983e709da2912119c23d04d9037e11c80b706ca07c406f82c5058e1cac36987130676072c11942c7863a09cc49e89a510710b1605b80df06ca0b143958713063209ca162c31d03360b141398b5111850b1618e819b06ae133424c88bb098a230a139cb37174d037e06f823995c6071c1b240df86ca2c6405080b715c614f406f82b100f609d413f805f04721b4c1bf85270a5214ac39387130a7e136c2a183eb06320d8c146843905c60ba411683c504e61c2a11cc32d03360e3402b839b0a56150c1b182e305d20b14163823908c2228a1cdc37f0727065c406438d83e211e2185c335099a2a341858aaa86cb0d94571814486cb0d941c6839186ae0e3e2668498871b217c58c80df016e23dc382890b0496206a1c4cafb140a1ff21c2c55b09ee2e4206fcae3028a083c01f8067041e00fc06e86a1164a05e406f848f15b50e0e05b8b9487030fb4254437f83e22d7a1bbc19711c50dd6366870686e7079422f849486db2b6c29e82d714810da61f5843686cb2eec24c430d951a2aac19a830b873e0bec2064305926e24f4094893a86070c6c18c893a81c7079c5c38b88804b038c012836a860307644e1425f882a097a17dc487084d0a5e189834b053e154c183829685cf0ba4432408f811e26f216fc387138d04164de8a43142a28e40828b7c85b72a54428407b89020cb427740518e5e26d43db403f8afa01ec028827f007d0b361a68b2a858709c4136839b0b010a6618982a505310ae61a5827104da0ee429942b385da09f2152c34b0aa60a7c18382e1018a11dc14b429986960a7c183838505c109f61a5829f053a14ec13e8298853723945e387a685330efc5564297959e10ba145c31b063221aa144c50b15b611b4087426b969a2eb2074c33101d1095e11c826a847f07a4196834b16561094214801d0936163411f41e7867a1382062c34d051501a619a81e7018a10a4515823f000601a2017c34d005e0a94236847104fa08fc074414584ae05144674257828a066c44641c7832e2142082c1c7020901fe55d80ed04ae288201fc07f00be137401f42878336230a002c2ed00090a0e0cd8762847f10141fb801884670c6454842318e32261c368422586360d842a5854e838f044453a4135826604d40e34223833622ca003c4850565000600080068443065c46e421f90522d84495421b846a0bcc5d7421783a6270a106c8b1159a1c620fbc23f091507be03584670a4221020e2c1e9020506e617a82f908c22d8c16483e3140106be0f080db02eb05a40ba41a783ea13ec542410183e22a42052c36d07fe2d1422c80a502020f2422541898062012c0c1c4f714a602aa075c335080e129c13b8b7905820a5a055c00103b20c8c58a80ab153a014c00f80ea82d72d4c286413d87fa2d8a094c13d0dc5041e2cb8af4802308042fc400d839e1542000c10703de003400881ef0cba041c34483390001041e008865d020e065c322410795c6041a000c001039a07bc18e809b044a088c4ed81af151d048627a85590afe261459883608213082423a8076820f00040c18011802202e42ec408d85da05c2008c00103de0c7419e8011020e0234094835f08fa06bc2ac855b0262294427b806b038a19840388a05152a1a3431a864708ea1482046c011011a11f4352408d8022000404d8223044a07bc18e833d09a6161c084808d08a6147c352410983de0cf4008805702121a92046c00103de0c7419e8223044a026c17d8509002202340e681d103b2198431a8369152a191a046c08d0002026c111822503de0c7419e84d30b0e0f8c28680110d49023600081ef063a0cf4111822501360b8c5d781890ab6134c2c38107002229f4046850d0cfa2bd414d869e811b00040f7831d067a088c112809b05f613f405581890ab60d8414481210ca202340fb864106d22b34316408d800207bc18e833d0446089404d82fb09fa02a404682308243000404d8223044a07bc18e833d05f6) (ReplayFast.packedGroup 6 0x7ec1b280b0830306dc0c541158a9e1d0a082cbc710a5023e0ec82b280a300340b18319001a02e417d805105c6045416b82b1069a2e8a028c2fb05720f5400682970172001418c83630ab613dc047834d0a620f0c209815b017a014408281c70512089a082cb9f00d60604082405186c6156c27b8051033200b2047c3630ab613dc17d800d052e02e418c815b017a09fc0478319178e00b217dc00d052e02e400283190a2a04541b1855b09ee056c05e827f002e023e0478b9e802f0d8c2ad8a5309ee1564100827f002e17e4069427f84fe050a16bc2e90f06018c46942b982be0032028c55914a20142030c3c100c10ace0e986b2854b1d941b386c085130f9c1f58744805b1b5c57d87f0802f1b841b38847040e210a002c00d02c6001400b8319001a00b4077811581720fcc171833b06c2156408a82e7098a0ba43c0402d800a00b4077c2a705562482016c31905120cec1af8559001a02e4077802d0f4103be18c80b9098a1d4c18c80ee853b1bec57d88108513005c0028289065a00340ef8297131229b424b82fb073e056c2064297843a0032144c2a70556248a002c00d02c600120a1c74715f61b0a016ca4d14a20d2c55e8b65005a2bba077c33b06c21564528834b157a15e45b2802d861e285a002c017001a03bc0a1802d0009050e19d80b906320d842ac829902861d4a002c2ab067602e418c835f0ab2293414c875103fa001213fc31906760d842ad84f7038e131439c81070d61071e3a08afb0d79050e26287a081df005c15980ef028600b6171802c82870bb452040ef85562572069c8810eae1fe4372833d020d01de3a88bc7109d005e0a1800d81de034c00b8077001a04243c581c7047f0c6c49d420b83360c320e3cab7039e24ea077c07701de24f4069807715721e2a084c2e9122d03be0068357021203ba045c08b0ad103be00b807b00ef0a0403b405f840a03ba006c01700ee034c006805f0f16245c17481c7018a1c4a0e3c31d039a2ada069c077002e2b8c03d40a583361ba2006c00d00ee017c48b82ad126d017e03b805f06ae0294069878b157224f2052c0a5066a07ac15882ed053e29c41df8003052d02962ba805f802e01dc02f8b19016e24f4389831d069d017e02f82ed0059017e159805e80f7065c46b402d853e0a5c1df802c80ef0c6400682a7002e01dc03d80a510ca071c492823902ba207a0e3c78306ae034c493803b09ee0a9406281a90e15029603d8077002e02945cd81c71572257c44282390415071e11f875281c707c40f98752814b005c03b835700f6034c0718ab9110a0294062872a814b066c4d288c310722eec05240e38ea6038c06286be81c7066c4d280e30ec5037e0f881f503e61d5a03dc00d05560a9c4908017001a0aac03b835700f61e840cb88e30212037a03dc077001a0aac00b82570f4201ec06fcab912b901ee18c81c70e4e027c0cb88e308ea145406f82e30a7601ea0e3c87f134a20cc0cb81c711c5095e0f881f30ea101de00682a7002e0da45cd807715c6065c469407786320d3c03b405f85122b6c107834b053a14f413f82d700be095c1e582b886d30034155801715c60dda1b2c06b05b90d3e0fa829f0826297c171844104e10c3658188ac85c3073c0e6871480770cf42c785010ab62bbc5508b6506be119c209806b0075005e47b800d002e0a9c476401785c2005c3bc8ab91225005e0068b9b002d0b8605b88f706ae0b84061429983fe0a62170c00d04e60bb41a5829d04fe0a7c503805f0882095a163c1d9179e156a062c1eb066a027c17d80c5053d0a960fe8b3714bd0a661a58a51149a02c4035829f060e104c25182e0805f01ac01742738556242a00bc0171215037e098806b0531005e15588f6801b005c13982a5001a037c0cd8b0310890a2e1f3882c81bf0a2c3a9833d03e60d842ac855b14a213dc05880df0dc10a96139801703362114142800d0ae909ce00b885e81bf022c525401781be005c18d831912760c6418e8713047b0a14119c19b1155005e06f8273002d038e5a88742802f037c0f88017001a0d5c07184c90f520cf41b085590aca294426f8a9501620dfc0cf80910116239c14388390fd629044f48169057a295a071c00d002e037c07187a9067a0d842b284df06fe082e0ae883881c70d5c2668499050d037e06f823303f6005c11e8912818b1074073801d087a28aa034c09f061900be18982a4802f005c071833d03e600bc034828b06c2156452880b100d62b9c0cd885104162112034c02f0606005c071802f067a0d842ac8a5115ce2e6c1b0856509be0d5c267851514f22392017c02f10d200bc0718017032e01a40f9833d1046235c1bf852514a20ac4058806b018901a600b802f032e071c46b402f858e038c19e831906c21564528801715ce07cc058806b0aca137c017834f08ea08240cd822b00d10d3e5af87f0858f005c071833d06320d842b284df06fe07cc0cd855914a22b9c058806b005e203423a820900d313a4401402f81c6005c18c81f3067a0d840cd855914a22b9c058806b038e182c37c802f1119014e0298000805f01a401740e3801a1e2c0068753002e00340718217047f05743a187a7047307c41c0421783e21e843d383e70951038e00b800d01c6085c1ab80d3883e02d4259834d0d5a034c5bd4217869a021c59584130f42)))) (q (q (q (ReplayFast.packedGroup 6 0xcec172835f0ab6294c27b835715f607bc10682ab040e052c162838f071108360a5881883df0c6419d82e506be156c27b8a0514a60d5c48582ab098a081c41e838f10c1071e19d831911fe1bfc15584c5020e21640a58814824302e40908319053a1afc18c833b053a071c18c829d0f420aac262875282430c640908719055613140a886dc824302e419d831902420b6c2bd82ab15ea1314083855914a221c43ca8149152a202a090c0b902a20cec18c812105562bd426285590ab61d3452884f70af22d9450281ee82430c643c9886f0af60cec1af8b9f177a156c035846709ee1484106408f910e052441d406f811e2a72031c31905ae01bc54a806314a20aac4a481210e310b6e3ca8319178e236c37b82ab098a041c426814910150b5e46f88db06021bda163c9490e322d8441342b394061db214bc297016e001414b80bd1202244c18c82a6855f001448042a7853a1de214bc155052d0a760ff85be852f0c64002829d0632001414b82a701722b145c1835f0ab613dc5028b9116a2226a153c31902120a9c4bf855914a20e2c0b18778854f058c48042978632001414b829d855e1b8438d80ad0d7d0a5e002829705660a9c18c833b053a0d842ac8a4d0572280c05c88ce857302e448042b386322ed4159810982121ea2159c2b312fe15645288a4d14060e2c3b642b391ba1e544a68a9514a2048214bc319000a057415982af052d0ace18c821f12fe156c27b8afb044e2e445ee8836843f087c4a642af81721c12153c0b912250a7618c80b917062444163835e852f0a5c38f86e5015a1b0a14bc6bf035307fc2df871a821322144a780ad83f616fa055c52516bd01ee0cd829c800b06a4056807b052e04240028357054e02ac0c042a7815602b408481a906ae133c28a83048353042405688f681170c7419e81f303520d7c0458130853b065c4454299863a2f1a14bc0ad02120a5c571827380f623da0dfc07b118d06b635b8a050eb906ae3898a051155003600686ce802f0fac00b40ef87d62432056c0ad12ea0012056c0ab015a001405b80b915c603bc0d681ab05560dda077c319029609cc07741ab872600fc18c833b06c2156c27b8afb032e1be2077c9130b6a2e4200bc1cb14ca06ac00b40c5840a2aa2056c0ef018a02b404340c5818a02b418c8005053a0aac0df8298853b001402687a085330d8419d87a8818b156c52980ad052e04240028357053203140c04299829602ba077c1090ef202b6084833d015602b40778af513d6238a077c0ab052e02b419e855914a22a54471856509be156c529831901de0a2c115819b035a203c14287fa81df0cf42ac8a51152a042446780ad8156001405681bf01dd02b61ab800502120a5c05580ad0302052c2b284df0ab6294c1ab84cf0a2a0a640f986e316be20da056c297015a0424055829c8087035c0218000853b00141ab8181813e06fc0a5830a815b02ac14b810906ae133c28a80ef0ab2244c0028a5116ca01ac5268aa108262bbc233819101e6081405683fb005502b6197818101590a664af854f10710a5e0848574835306a427a809112c903be19e80ef15ea2572146c00b0513067455a4275940a2bec402422d8ab2156c52884f7152a0a72113ca0515f6200a0e3c14b0f42041c3a141b78f46041c3a241ad82960012077c33d06320d8455c80ee8243076418c8120822b281457d880682130544002410596c207644e1883281570014026c423053d005e57d804516ad003650287fe800b00144348005020a013418b800d002e098408a4017863a005c006404d809a001400680b90f1501360068005052e041449b81fb067a0d2c026893d0212045c16e893b00d602c42808a53130e056c411404d800a0a5c49b8bc7009a00340028105127a29bc28a88d6809b0cf41af855b173e2e14026804b14a613dc4c3800d000a19d405580bd0e2504160068005020a02f40c3c31d0e25045605e8b94820b02e43c5810515720422082c03b013a07f419d847f059e2f1c56f8a5f02620ebc209806d15fe09d4268844d055e15cc2354051907e281436d4017817a1c5a002c0170556014443f8051001a0a240068051002e001405c875311060c6401d8bd1017a1b82028c051002e0aac002800d12b602e405e82ab0f4207ec077833d0556061c3934051802e001400682a700a204144ce895e820b02e43d38ab91249014602880b9017a041408a418785ba2f440358b3a820b0d64153810517a214044ce87a9036e249a08ac319020a2f442ad835f067a26743d44105933a1caa028c0bd00a202e417181fd0676041435f8bd103590416153810515721c2a082c31917a200ea028c33b06320d7c2ad8bd101720c6419d835f0ab20a6435f402f9106153c3fb4017801a02f40028297001a056c00b8051017204140178362820b156c52980af822a1e9a017c2e30f420c643d386bf07ce081c0c3858505f21504146822d04d9005e0e38319067a0d842ac8a51052e005c11382e3005e09f428a402f86320cf41b0855914a222140178b64802f071c18c833d06c2156c5298005001a056c00b81050a9e2f1c3f84017801a005c10e8514802f0034002829702b6071c05780bd002d01de18c8105067a02bc54a8077040e1b5a0e3c1c700a10a5e0b1800c851326744424227867a0b6a0e3c319067a0d842ac8a51036f) (ReplayFast.packedGroup 6 0xbc021805f016e0c6419c82e5070a0d7a02fc319102a02dc37f8afb008a13e427b85410ab62e6c0684043805e018c0218779063200145c1833906be15645288b05119d010e021805f00ee01ba031c005005e00fc02f804300de018c036807782d2164a037c02f0ae9017e0178015000a00fc02f82e506320ce41af855b14a62e6c03b873b00de06842df407786ae133c18c854f011203c2037c81d1386206202fc773102a240c19e854f03ae270c02f402f817200fc021801500de2d2c05e803f023e0c64172833906be156c529807712ea0c6405682e506720d7c2ad8a53005d01de03b8105036d01be0218015007e2d2c01f8005017a26743ca82c705560cf44148225020e1c72021c043016e010c05e806f0242050e144814f0015048618c817680df010c05e82ae80c70cd40f58773063212cc5558a6d073e025c5c18bc71191017e2c3854300bd010e00a803f0632001403180b900860ce4172835f0ab613dc1c481470dcd010e037831900861bfc40a84f909ee01142a0855b1632034647f82ab15ea033e1f5828e80c70d5c03180c280df0c64037833905ca0d7c2ad84f714a60e241ba406f8dfe20545b0890280c7005401f80d10632001401f899d00c60b9419c835f0ab6294c27b806f0b7e0684067872713861ca2067c275140a0ecc286406381a20c6406782c7067a2bd42ad84f714a6018c103823080ef1abc2a786c080c709d438e405f863204841af4015802a017c0318157119e06643e9406d863201b415588fe80c702f405c814b007e2d2c031831905ca0ce41af855b14a6047c03b829b0d7e081c3d0411f933a00fa031c0b9007e00144ce8b4b00c61e52037c31905ca0ce41af855b14a613dc0a182ab00de0a9203bc31905ca0ce41af855b14a6156452880ad00ed03461a88116819f1e4c35c875f08f6033a031c33d00c5033e0378796802b00fc241835700be05a400a8149057e096c04f80c2802b017c581815b00be001400a890080cf05a410480d0802b00fc00a8461019e2d8a00acb9b06320b9419c835f0ab6294c0f0848300ce2c1c06e811f02d200540b941b994a613dc5884067863203c40dc820710ba02b43bb401580ce005206ec48303c22c1c08f80dd002b005429e41b98db202b435a40f190c202b43bd40d194ae00cc23980f114f5017e0a5800500be02f418c80d1016e05de42f80ad0ef1034605e890080bf017c0ad80d0828f2b3438240d186320ce4172835f0ab613dc3828a051135017e01f80050572017a066c58d0199033e20283f701a2163406741438d7a28143b0405f80be050c19e879482870c641af8af502432e0c4ce857a80bf0c642ad84f702b6010e37f8a05112900fe01f805f00860c64002894f06720b941af855914a22ec405b87a8822b02dc3b3403f80be1cac02f8043000a00fc4a7831906720b941af855b09ee017c57d883880cb0d7c5788564807f019401f408f86c60b8c0dc4065850e253c18c833905ca067c395835f0ab613dc0b481e11496015c0b980db0fd5017e021805f06320b94575856509be07d45af81150086048402f806506320a7405b874280cb0c641728aeb0ab613dc12c846900ca0e4c57d86f880cb0c641728aeb0aca137c0fa8b5f00ca079418c82e515d6156c27b86d305ae292a032c1f506320b94575856509be1b54109405f8242010c0028221022a010c002805f0286010c0fa800502ed017e02f81e3011e149c52988290a9e253403282c4811f051c047417796be20a2047c15510e1017e0e0805f0a4a149c52684f7175a023c233819f02ed017e02f88710e36067c04a81770102119c135405f83ea0c6412c8aeb08ce156c27b808f00be071c5af86d0838f2bec0cf87ae83830c640a3852b0a862bac38d89a5177105de02f87de828f0dfc4144121824204540218b5104220e42090c11500860574002812116060c641728aeb0aca137c0fa814702ae084c0cf8992828f0c641728aeb03821592090c12102870cec18c852b0a86050a090c19f0241050e5758af50af504860ab86e30fc1045602180050336088c08a831905ca2bac2b284df03ea0c6445d82ab098a2d7c0cf88451006051c3e2411586320b9414e831915d6156c27b876302ba089c05b86ec821311a42a440d388c205da047c7f315f61b72021c08f008602a605e89128087023c14b80050152010c05b833b0632034c155806d05ca0a741ad8769167a1562036c773093a2322021c0a9011e0a5c00280b70632034c15382ab06760c643b9865303fe15e457a84c503ce0a8c23385590ab621642098a510a2e052c5b2881500d601b41f58b6f0f9a27ec021889481a71ddc14e88fe815302f4047c297000a04840478ac50e122414487897f05ca0aac2ad835d14a6227c10383911229023e002872b063202e45da81c705ca0d7c2ad84f7011e02a40a4822d028502a605c83190211023e18c8bb5038e0b941af855b09ee2bec52980d302760774103808f03be052c08a80a9028507760a4883481a70c645da81c705ca0d7c2ad84f703de0aac0ee80d3015a09fa0eec319176a071c172835f0ab6294c0f7820709ee281457d81dd041a1d5c424808f015316fc0d080a905af015c162c4611505083618c80ad0f5107be3d280ad1101071e5da831912961c7c083882b02920422090c297000a04840e387050632)) (q (ReplayFast.packedGroup 6 0x82c5c54035817a0032005c01500c6023c0028015005e018c08b8071014a0bdc172800b05fe119c54481f311ed002e0028015005e01440318067022e01c405282f705ca0ce4104817f01a214142818a510a3a1364292855905aa0b4c1b1846700160d442588413006a066c11587fe806b224c47a885710260ab40fd811b027e067401a400b8512055c00540d1976227d457040a5802a018c0478005002a018c08b802d0ab2294406980630285019e2c5802e80c701440068243005d01460068015017a01440028015001a019c03180bd005a15642ad856514a2294c26f80f10202261c05287710e7a29e40a5874a814b00b42ac8a51005e00541ab8ae901a5019e00a800501ba045c019805186362e2c0cd88ac806700b42ac8a5101a100360178015000a003402880a50e2624ac4bf855b09ee00cc525805702fe019a019c8f70906079458384b70bb62b6c1ef8473012600cc1b983a303850296006802f00a20d5400a8005020e029418e8105022f088c4784107822e00ba028c00d06ae014406180cf969600ba028c00d005e005400280510e1a1adc374819b0dfa033c18b8260819f1ba40cd86fd096e02b404486da80a30054002831d00a2041c01685590ab6294427b8a05019d041e478808b0f09014618e800d005e005400284b7125600b42ad84f7035a02b4044805081bb2674017400d802a1c4c5ca8005002a00bc495802d001a041c084893b0ab603742ad8a53104614bc49b4109973600ba06ec16901ba07840dc4107972a001400a892b020b00b42ad84f703550036006857482031e245d888f481e31e345d888f881a72ec4056885681a323dc5d8878a819f224c5d881ac801b02e45ca8005002a24ac016855b14a600340b480cf01a21c5435b8987015a1b3c0a486da81a305a40ed802d0ab60054504893a819f076c5ca802d0ab6033c50487110d6e054c05686da819f24e43c68153015a21aa006cb95000a0054495802d0ab6294c27b81ad015a01440a980cf01a22814456898702920032068c0150e25033e5ca8713140a22a2057c31d144501b6172833b03f211a403682f715bd023e0478770814b029437e4087865a11843874073863a0a72037c071166e293a01fc33b09ea13dc27e8a4d0ab616245508b6d06c100be01f802f002a02f411e88f680c7229c0cd8062805f0c0c017406d940601cc084402f800a0054017892d007e00b42ac8a5100da23ec5d880b70f1d01b605e803e805f00fc037801500da021c01782e504b211a403b88d6810f01b400a823280df0054002806f010e24b4016855914a22ec43c780b7007d021e0378015000a021a047c19b0eb9021e49582e50bc624ea037c06f002a24f2037c03f00db00540028063053a02dc05e877080c702f4478403f802a061c00a8713000a005401f8063125600b42ad84f71496015c0cb81ab00cf034c46b4063925624f417082e5008707d419d8a8e807f005401f80b911ed00fe00a8187005e005449e829d0f1500be0028015125500b619c8990802b00b405b802d002a00fc18c8005008600bc031833905ca0d7c2ac856514a2137c5d8874306fe067c3a98065829e1cd2031cb9b063220a43ca894703960aac289402f813e0c640c6802f06720b941af855914a22ec40cf87350506021c1048062805f052c18c8795128e21c419e82ab0202065c0e488dd033e00ba021c015007e0c64032833905ca0d7c2ac855b14a2294c5d880af06320b9419c835f0ab229445d8821106ae010c2678089042e1d4a032c015042200fc002835700ce01b4267808900ca20a2036cb9b007d019e4a68795039e0cf44e1806680cb253411c887080870b9419c835f033e15645288bb102b21cd2017c7df01f222ca016c02d005e005401f8319000a1b4c38d833905ca0d7c2b284df06fe25d4370402d802a010c017803f06320014032897f0ab6159427b84df15f62814040819700ae01b44ba802d01a61fba036c08100ae0c641cd80d3044d019618c8065163220a457d804509f215044a382ab019e041a032c08b0f29010e0178015042200fc18c800506ae019438d833905ca0d7c2ad856514a6137c036804302aa2ba2036c37f0da5019610f833912fe156c27b8afb106e2e6c0824043873a1b2a017c015007e0014021831900da0ce403782ab005e0284107811d011e1b8408e831905ca0ce41af819f0ab613dc040819700ae034403281570f6d0346502811d1089023e0cf81010336065c0e686f90dda018c363406f80da0c64172833906be15645288bb102ba1e84050820f0336067c0cb87e51176018c471406d8296019c43882ab063207c4111871b039a11e4080821300ae149c295853f0a86023a033c15d128d018e0f4806280cb07a4230816901ba05ea031c169163e019a00cc41b0031010e00a803f000a2e6c0218063067208441ab84cf0112220c18c895b055604040e6872880c7252438e814b0556073443981f1042611e42958543012a0d8a021c03f002a2e6c18c81cf00c60ce417289c306be15642ad8a5114a62ec45c6819708a601b4032806f023a010c427406f82961d42036c339039e270c0cd88ba80c700fc00280151736052c031819f14f2055c3dc40638632149c2958a530a860a2c38c857b17a20d8a02fc19b1169010e050856f01ba070a017c2110ae9005600a803f000a) (ReplayFast.packedGroup 6 0x20e5818357019a05bc0028151018501d618e86be80db048c13d405586f20dec069403783ea0252007cb670ab500261288a3a800b00140828011019a0b940ed82cf00ea07ec03880ad05ee2a24233800f040205a402a852113ce002401b8083014605cc188813502260382007c2e500ea07ec03880ad05ee2a24233831b00160b3c1ab800f010e1304078806d12bd03c610184bb13e212b417983091531021e056831d063601ec24c84b7160607ec57085070b2202b418e82cf01e21caa03dc0bd0e5101d603d8169001601d426081db1606040c01687a70ab6282435f407b859e002c03a84c106ae267405e8103005a1e9c2ac855b0202293415986c280eb056c00582cf06ae01d45818103005a1e9c2ad810114a601ea02ac1fb059e02b403882f71512119c274805514f500160828163020a056c002401585020052002c0cd0022041400287950016045c0438119063a0cf41af855b14a604740b58948823b0c7412f80e90d1e00c44a8411985c62e4c0b8894c81d309dc1a880e90541021e08b831d0662021c4138bb904be098441540878662045c18e833d010e15ec1af8bc70ab2236c100816904c2062c4a74087866209840ea811b067a02744a784d706fa163c0b385170932021c5b14117817a1c6a088c2ad15f901ee03d86bc800b269c002410d8906259a083c10700090426529816a82070c6c18e86c080f71abc4c386c080970fa40eb807a80630c740fd833d0262068c1af80310096156c529810281af034406b41038a5e060a06ec4c101b9004642280cd020a02f43a986e1063a040c442829d10e2004455c82e680230cf45e3835f10a200442ac4103801a02f4370810905ce040c1958125011a220a084c0bd0dc20c743a9833d03b62f1c1af8b4b10a2156c5eb8882820f027c1484105819a2c0c2ba410385ca21c2080c32b09ee294c58a851f0a1a015c22983e3052a0c3c195821b059503ce26b872681e3135c4718a030e310336050800a812b0c7452f8629012a2eda036c06d11c9013e239846f009e0332074c277065629f406c84fe81af07cc53c85250a4e29440598189016103460f980cf86462f12066c0fb14fa08ec10c40b5816a042c08689c4816b2834088899880ef26e44cb8253135900d603b80b9164e055c01a4077806a056c0618b0300d31e445ba4035806a01dc09e8068811f13040614069905e01dc01a8b59120e01dc24c8069011e02dc0fa80d11261023e01a84b312b101a6585806900ed021e0f2812a80f30ff425980b5085a06940da841b09560eec2254077806a058c5ba4035806a254a035c34b00f101760b48399079e2b5c1dd89e6806b017405c8035120d0176417805d00d601d610e849880d71e4402ec06b006a12043ba890900ba01dc4658b330a0213dc142870115f623cc03a896711f901de02e806980ee030a02ec03500d6242404380c303d60cd4240806900ba2c4a043c775112e23f41c585070b222a8c0ce885b029e1f3a035c035019a01ac5a5881680d703345a58b0b019a05a4035815f010d01ae047806b0199023e01a88f307d600d40678701018a075457d824b09f2216c28c814f011e1f3a067c077019b03343c88978819b1e4401a80cd06621204380809f03d603a458940cd806a03343c88816819b033401a80cf0f22225a067c791014e23cc1f580c515f6092c27c885b0a32053c06b87ce819b1c8401a80bd120d00d601a895280d707945b18461131601ac066407984ee27b418a82b500f100d601a80cf126202861a98410806b00d42ee401d86a6028413b83070629000e4c58351066214e435084290006043c00e81b1000d03961a88a48812708bc2b8406b87ea100c0494035905e039408080b70f360cd40f580b70f3e2d7c2928a5116261204570803500ba1dac5b28944806b0cd40f58b13090200d402ec34b01e100d60f580b70f3e2d7c2928a5115c2293458981cb128a00d45778aa116ca119c209806b07f606445b780f30fba01740ce88ae8203033c08080b70f0d040607280cf126a07d40e58211068608ac0cb81a70a4a23544338a5115c2060449440f1813e09dc09640e581ca07ac5898335013e1204074c27706a204b2072c0cf1261034e20180e881a3299439040cf92a620bc06780170e4202dc3cd40cf8422033c5854035806a21b2067c9b7033601dc45c402583d60cd454b802480d313340344035928a00d44a0408f8626120406b808f025d032e07281b280c3082453d84e900c212c2064c179091e2c92062c817008a1c02052c0c9019606ca047c89702320794062407b882a0cda033c1e5020500ce18f803280c7125c536839f056e1032028c1cd006b0d0c0d3403383e2268a005c00b001a00540cb88f6801700340058015037d003601980cf001900ce00a8005006a014449580b7047e00ca028c0bd006b002c00a827301722e540028015001624ac17288d7178e1e2a006c00b002a001400680b70172045c01a807b112500d600986f503261bf2006c00d017a002c0a2400d8016001400a892b05ca1e2c006819511ad003644582990dd1002e00580b70019002e005800d00ee00d4005800d013e00bc2418015000a042402887850ee21e345c78789005a156c2b28a5309be261c53c873d057e1d2a028c109006a00340178015000a0d5c4958ae901a229442ac802d0636))) (q (q (ReplayFast.packedGroup 6 0x13340704011801e072c021400f817a001c0418003005e004405e80070106003c44e831b0006227c19d800506be156c529814b0ffa261c0aa8898801f02f40038083000600bc007801185ca0ba444a81031121003e0418005000600bc08280bd002a0d5c266800f028900360268004800f066c05e8011000e00340e98003005e045c123400d800600bc04f8023002600640064023800600bc082800d80460034001802f013e0a440ca88c88047003400a8003005e027c0028357099a004400780138522240a007c06d02fe029c09d80e115562a341b583ab01ea114c16082bd005600a40074011800600bc1748b83020623b2007ca2f13ae143c4f1803d0046011c063400d832a233c0ca82e501060054001802f000a04ec1ab84cd02262aac546896f01c207ac0128453075603d40368b1300560af4160802913ae282c2878a2f00460e542884007800602a2002c0cd000e1d4c00380050ec6002c003800d134e01d4003879500f2003600280070ec6003400781d300162cbc01683e305ca091a007c00d000e066c0058b2f07c605f405e81fd06761dec3b781050eee0ab41eb400d8016001c00280030ece269c3cc80130d8602f40cd877c800f001c0068011001e0c740098acd09ee00ec438400f801a1b8400589a7000e003400880bd02fa003c00880190336172442e82ad10a9003e0cd8858800f0034001800b001e001c4d38874801f000c00880bd0336218a006c005001a003c018831b053a0cf400589a700e604242ad807b06bd00c6007800d000a00c4005805f134e0c6c0d4405f86360a74244800b013e02f4597802d08020a441f1808501462252018c00d001e001418d829d067a002c018805f134e1baa02fc00b013e02f4597829102fa0f8c044889480630c6c14e800b03a600b44d38719082a2d4c19b402d8016027c05e829103362402007c00d000a00c401680190016000c00789a7116d00c60068005005a0c6c05680a70016000c00788b70062023417488a4801f002c0ec831b00062b3402d84fd001e162417182e903ee0c444b3891c805b003418d81fb000a02b40058003005a269c38f402d8016000c04f80bd165e0f8c016819b05222412016c31b000625cc44f400d800a0034016805f0032002c0378073134e22d2039c31d03a22b3402d84f5001e29440488b6480df2dc4005405f8186001400589a711662b3427a8a4d15460372016c00d0186002c4d38003129d0036006800b005a0064039800b06ae023a016c02d001a002c02f806f00e7269c38e406f8902002c4b3871a80bf2e04283859101e500b600680030e550036002800d013e002c08280bd003200b4148805e805b0a44016400d801a01bc002807300160ccc04f833d05760a440be83e30336022645888a1055a2b72039c0bd000a002c0cd8b8100e229445278525082a0dfc03980eb100101be04f833d001601bc148800b066602f447f82bb02fa0f8c08888e8805b2dc4481400d813e002c001800d003204141488950801b02f404f80050016000c006802d03360a4445b402d800624545ad8904801b002c001800d033622fc01682ad02fa2292006c00b017a0cf4001891506d602b45c0807105ca015c17b850314a213cc26c855901320b4c1b1817d04a223ba003c0110006004c3724003810600340018019000e065c4598b2911190036003800d1135000e0728002805b07cc29a4003800e033400880890016001408080030eca0c6c53c852b0a8600b4086875e8203001c0088089000a000c0068357099e022c00581f1000e065c3768333165e15841f180970952223a044c007001a001444d40078112000e00583510006001c29c4089811202dc08040898202041c085819b0111045e1f18b2e81130c6c005800d06ae24043bc80ad0112217a085c00d0225040e176823504d9039e0f980e68113022421084ce8203066c005800d0e0a004c086890081cb039400540dd8026251a061c31d015901ee17182e902e22282006c2d1001901e6009810a803b00740614073921a066c45e401980f6033404180790636037405e801902021d6a00cc00b01ba0ccc03d80cd05ca0ce403c831b06be156c529855914a201cc041819717622cb4416875908a60f8c10480fb15020a5411d830f04f2013c0b6801909610376081807b019a01e418d807301060374080c0ad02aa004206ec99d0eb501e6039807900f6020c460407380f6033403980dd017a0b9419c831b06be156452880831136020c5d8876281bb01ec172833900e60c6c1af855b0106002c167835702021bb2039c073001601ec0418105118101ce03d80cd0106045c06e87650dde01cc462411780f6033404181030eb6227c03986e6820701ec06680830dda022c3b1407b820601ec18d80b7017a066c3bc80ad02aa217a081c1630205042e35f80ad0dc101e603c800a80f7004c08580dd00f5042e081810b0227066c488410b801604161fe89ff14560b041b541038026066c38240f1949a090202ec1db00b9034e0f980d2800b05bc002400f867a003c1af40318de218dc01888be81df0fb407740e783e21d52070c1eb151a0fd407340d383fe07ec43140a395e61232000c47f03fe029400040078376001c087823b080603ea022c04513a90256389854f0da500065b2800115a5021e16f810b070e283a023c4eb008d) (ReplayFast.packedGroup 6 0x1de401e815b00422444017800b00ee052c093803b01a6007c489403b807a056c03b88f7007a056c0a5885f007a056c010891100160f9c0398349005e0764023807702ba055c0fd832500820dbc54e856b0afe015c02d8a5115c21f4c18986a100920f5405a84ed00760ac444a404984da08dc062827080830c941a4837105e21f4c1ea8086803f007c326804910ad007e0ec8059003d0086039803d005e002c03b80bb02ba055c0a5815b0fa61de40f488f7166e00844898041078a0f1c4b888ec808301041b78a4f00e209f4480404192fa12641f1804111350086010804c80830c84502842b09f100f601780730176055c0a5803d033e1cd40288081008200843f54081839a001c109405183da071406f403d805e002c023807700e602ec05f815d02ae052c0cf81cd007a022c3e0873700a2066c35087c704261cdc3ed85250a4e294427b8bb101021f8402b82eb00762c92045c323033604e43e1809b13ed00f60f8803c805f01cc05f81570d8e01cc05f815b033e1c12005c073017e05740ab815b0116002c0f4848900ee057449b80730176052c0ad809f0eee217401781fb06420ca424b84610c8622ec1da88fe813f01dc0ae8937008e002c03980bb0296066c45d849904ae066c45d81cd0426149c27b808100ae0322005c15d00e602ec0ab815b0016027c3bb409b80ae028a005c15b02ae057403980bf0016022e362819f0e05002e0ad815702ba011c00587d1122206740cc88bb119a07840ba400b80ee057449b815b0296055c039808b008e002c0fd8321033622ec0e682130a4a149c52884f71702020402b80a30135002e0ae815b0296055c0398077011607ec49b8321033622ec0e68047042614942938a5109ee2e0404080570146002c4a440a383c229644b9845305b1002e52a846308b6002a045c85d033e1ef2023c15b02ae0574023808b033e1f9204fc19f0e65026e32189488117020c3e84049882a2a8c52783a70312163a00fc34308fe007a023c073008e04cc09b8077017605740ab814b02b6022c18984c7051a15bc029804881172d8c14640518d9201443f640498fb21f4c3f483e7063e038c4b94047808e15b4039404780e601dc023815b02ba055c17883d501160124057408b8092067c4764083833e242a03fc07d049e26fa03ec06d0012098c12689b08013099c132800880ef1554039c15b003901b603b899704d2095451b405f80821f4a019c03300fe03b41144059868629aa029c19f009b0664467404785e213c2020c19f032e1f2201ec1f30e5d00ee204846307420b22019c07f0066097412289b0806726a41288a24805f006448584c312b5009605d802504220072015c0b90039009605c806c803f026c1f3801e802300d4023400182a2057c10a821d02b602440008011017a058c03480350052009401780d5004e2ce401580fb16aa01f425783db05fa0a4a017c025012200d404683e9007600bc05a80ff077a017407b402f806a00bc1cb8a9a805f021c01d40018002058c01283e9006a0232000c00102c60092000c0bd02b600d405c80290122023404780ad03aa14bc4bd856b0afe010402c8000803b027c0b0801900be066c026809f014600d40458033007a007403980d1160600ba019c035011605a452b81e101b603e422989cd179600ba00ec0190336013405280570066053c00e4033806a022c0f88033178a020c1918053005d029601a808b0032055c01e83e90ad602dc017405383c62c4a00fc1d9040e15ac4bd857f003e294405280b100a602ca062c581053d000e001882080d3000c0344035800600d2061c003018902be001896a815b000c35d40a980060ea2051c0031615028600188e0813f000c593409980061832048c0030fe9023e001874e811b000c43d408b8006255a044c0031265021600187228107000c498407b8006209203cc003128501d6001877480e7000c3cd406f800623ca036c00311d5017e0018906809b000c45c4047800620c2021c0030e7d00fe0018816807b000c417403b80061eea01bc0030e0100c60018724805f000c390402d80061f8a015c00310cd00a600186de804b000c43b40238006216a00ec00310f100660018952802b000c3ce401380062422008c00310f9003e001891e801b12e428a400b853e110c08784c6800f03c4292400587d20f9c409400381060334002800d000e000c19d800b001e1d6c0fa8037082627b405782e50ebd003e003831d00160034045829d134e2252001c003113e022c3b34007801a001c376400d801a0044009800b001e0b8c17282e902e2269c56681d1063a000c48e8919033600fc47480b90efd0046008800f05ca002c4d3894c80230044002c1510009004600583310902001c1ab801c801f004419d800f0025000652880008027004c0038005029a067436340138016028400385748023002c008831d159a13dc2ad835f134e002c00180a11769004600180070e55003e18e83d306bd001e001802f0106001c00782e5013e0a44459400f816e003400c8013001e001c04180110ec204a43b24011801e00640fa8013000e020c001802f002a004418d8b5f0a4a269c5288bb11169005600a80190026003c0038083100204a440240198106000c003800f002623140e7831b156e045200ac14b0009004e001802f017a00141ab81051646)) (q (ReplayFast.packedGroup 5 0xa400387790002006c00587430f42009c0a780e30ea62d7c2928a4d067e1ea425a84990505009e01480150ef200960cf8734803700a400387a10f4e00a4000801b017e1afa00dc01500521de40058743019e038c0cf8064800f00042aa800b002a009440d80071222000447b80bf16c21c12003c025000e0054000801f014e01c400a800b0002006c489838b149e140420984f715f22e4200dc0150016206c0008329096a006c124802705e223dc0208044804f100c0494025976229442928027004900ae4118673106d0096005800104560092013cbb114a214940e68b96800f0054005890b10662ec40e58a51000d009605f86d28027004c0004023904624ec0678712800b00540058911000a20641f480ef126d00762aa8000803307340e586d280270d1c0094017817e000200ac0c10001004e29c843f15d90046177856c800f14945cb4003800e0dfa000c017000200ac0af814f00d200d40058b030006244400a80e70daa084c4d385250be601e2001c001029e008c005815f02c2006400b8069160600440158035000600dc03a8323009603a400940038002058400c802b029e000c005815f002e01a458180230022075c195803504262f14067852505ea293454282bb09fe00c40288b16802300ac04c803f0022010c36980d70682269c03d40178002058400c802b02be053c0348035001602a45818023002e00fc0088003030a25ca00bc035003a244404280170111007601581d7030a12342c28519152600f40018bc4800300040b1801c80030094000801c804b04ec01280a100590096034802f0016076c013802f00d20174012402782d2009c4ca89cc80a310fc06c401b896a025c25a801b119e065424c889a801f0f1c007404d849a003a024c19f0fb1011e3ca8947120220a44a781bd0e3620a400b892a80830aa4007403980a6017a019c039001d00261388009001d00a605d802a804b09bc019800f801e0124476800b103e009448b80411242005c0144041801e010449284bf0092011c4764041801e010401440498182003a023c19b0932228a020c00b103e00945b08916804b003c01280c111d90096007818f00821c2c0128927021a01043858025124e07cc007891b032e066c57088d3114629440cf820900ce1f5c49280ab035e207a020c0bf001d0096012878303e6003c0e686a90a4a084a014c0bf0e15008e01a808d00d2000400581611606008c0488019005200ac068808e807b030c037400980da01f4004807f135d00ee01d803d0f6a1f6a01ec3e907ce1eb201dc9370f620fb43f3402f80160592010c0950e51007e05f8704801700f40ad80730176) (q (ReplayFast.packedGroup 4 0x5400580130006053c01c828d0e6a1ecc3ef820502d208ac292818b0fd611d4166814114f5000e009819b0006001c0148015001600040718019044622ec0a288030ec6211408d809d039608ac2928a4d0a362a8c4618515096a082423a82cd1182104c23e80ca8033000c0098197000e00a40058001003221c43ca8947105223740e5801d172e14945268aa3129e12d44a680d1017e1c6a00ec029000e1e540058829128e005400080bf0e36011c12580d1012e24ac02a894c8033000401480e30016007400f80bf003200041a3800b06520794031401f80020dbc13e40198032084c2938a530042007c5328023126d007e01588328027000c00a800b00021f4c485881b029e217c00e88f70496007a006c2eb0001000e0038029002a002c00081610072000c3e687310f5600343ea8027097e244400987cb0a9e03c42bf402782c2005400387cd004b190c0004003802a058401c81550002001c014800b0e6a1ecc3df87df001a000c3f540078016009c00b8007002605840128bb10a02067c02484f70d8e2bec3d940258052001c0b08025004f001c0138071002e00b4000815502c2005400587d310be244c5c083490a0213dc5c8828900a6013c030402d96ca140427b80150016004c5c84027805200543bc401b95da014457c4007802a) (ReplayFast.packedGroup 3 0x740038001002a2402000c025000200342248008800300440058013029e003c0008003000a067c01d4003801a002c0078001081e000c01989c1137601344d940018002002c193827700360a4a007c017003a003c00a801d0e0a00740008025096a0054489801d0562000400683450052005400c8afb09ea2bdc3bc4019803a0054005881a801f003c00c401d833e000a00cc0150106000a007c00f0862004e00a802f01fa000a007c431002a00441888001029e0f540018033001e258447b83270ac201aa008c00105de0a7c00882c3029e09f2001c0070052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18090 : (runProg 6 (evenMask 217) (s18090,get4 s18090 0) p18090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18090 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5439,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1580 93),(R Z7539 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2776,Z4310⟩,⟨⟨Z557,Z5583,Z557,Z557⟩,Z1924,(R u109 (R u93 Z3141 93) 109),Z4618⟩,⟨⟨Z992,(R (R Z5740 u60 60) u124 124),Z992,Z992⟩,(R u109 Z2315 109),Z3462,Z5143⟩,⟨⟨(R u28 Z1368 28),(R (R Z6599 u64 64) u99 99),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u113 Z2513 113),Z3874,Z5273⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5476,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7733 u99 99) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2822,Z4387⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5611,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R Z3235 u64 64),Z4720⟩,⟨⟨(R u93 Z1077 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2338 45),Z3596,(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R u29 Z1468 29),(R (R Z6817 u64 64) u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2554 113),Z4146,(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨Z264,Z5515,Z264,Z264⟩,⟨(R Z1788 u39 39),(R (R Z7802 u64 64) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u88 Z2873 88),Z4479⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5650 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u106 Z2182 106),Z3305,Z5071⟩,⟨⟨(R u88 Z1181 88),Z5853,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u45 Z2395 45),Z3675,Z5218⟩,⟨⟨(R u93 Z1491 93),(R Z6864 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2614 113),Z4190,Z5338⟩⟩,⟨⟨⟨Z502,Z5540,Z502,Z502⟩,Z1834,(R u106 Z2991 106),Z4547⟩,⟨⟨Z932,(R (R Z5699 u60 60) u124 124),Z932,Z932⟩,(R Z2241 u99 99),Z3341,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z6006 u68 68),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,(R (R Z2459 u16 16) u64 64),Z3762,Z5243⟩,⟨⟨(R u93 Z1531 93),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2731,Z4251,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1592 93),(R Z7544 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2781,Z4335⟩,⟨⟨(R Z563 u76 76),Z5587,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1940,Z3158,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z999,Z5746,Z999,Z999⟩,(R u109 Z2319 109),Z3467,Z5147⟩,⟨⟨(R Z1408 u92 92),(R (R Z6626 u64 64) u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2517 113),Z3879,Z5281⟩⟩,⟨⟨⟨Z88,(R (R Z5496 u60 60) u124 124),Z88,Z88⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7741 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u103 Z2830 103),Z4426⟩,⟨⟨(R Z694 u16 16),Z5621,(R Z694 u16 16),(R Z694 u16 16)⟩,Z2042,Z3258,(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z1114,Z5802,Z1114,Z1114⟩,(R u109 Z2358 109),Z3617,(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R u29 Z1473 29),(R Z6842 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2558 113),Z4155,(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5520,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1821,(R u88 Z2884 88),Z4510⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5657,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u106 Z2186 106),(R Z3313 u124 124),Z5086⟩,⟨⟨(R u88 Z1229 88),Z5858,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u109 Z2411 109),Z3719,Z5224⟩,⟨⟨(R u29 Z1501 29),(R (R Z6877 u64 64) u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2660,Z4212,(R (R Z5360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z506 u76 76),(R (R Z5556 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1838,Z3018,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z959,Z5711,Z959,Z959⟩,(R u12 Z2260 12),Z3372,Z5118⟩,⟨⟨(R u93 Z1281 93),(R Z6538 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u80 Z2471 80),Z3827,Z5247⟩,⟨⟨(R u93 Z1535 93),(R (R Z7271 u64 64) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2749,Z4262,(R (R Z5415 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5453,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1606,(R Z7560 u64 64),Z1606,Z1606⟩,Z2786,Z4352⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5598,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,(R Z1971 u104 104),Z3199,Z4691⟩,⟨⟨(R u28 Z1009 28),(R (R Z5750 u60 60) u124 124),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u109 Z2325 109),Z3498,Z5161⟩,⟨⟨Z1412,(R (R Z6763 u64 64) u68 68),Z1412,Z1412⟩,(R u49 Z2529 49),Z3885,Z5298⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5501,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1736 u42 42),(R Z7758 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2840,Z4447⟩,⟨⟨(R Z747 u16 16),Z5639,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 (R u106 Z2110 106) 109),Z3263,Z5059⟩,⟨⟨(R Z1121 u24 24),(R (R Z5808 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2363 109),Z3632,Z5197⟩,⟨⟨(R u29 Z1477 29),(R (R Z6850 u68 68) u99 99),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2587 49),Z4174,Z5323⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5529 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1825,Z2942,Z4519⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5661,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2209,Z3317,Z5096⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5862,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R u109 (R u103 Z2422 103) 109),Z3735,Z5231⟩,⟨⟨(R u29 Z1506 29),(R (R Z6970 u64 64) u70 70),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2677,Z4231,Z5369⟩⟩,⟨⟨⟨(R u12 Z519 12),(R (R Z5574 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,(R (R (R Z1869 u68 68) u99 99) u104 104),Z3042,Z4606⟩,⟨⟨Z971,Z5719,Z971,Z971⟩,(R u106 Z2279 106),Z3430,Z5126⟩,⟨⟨Z1327,Z6544,Z1327,Z1327⟩,(R Z2482 u104 104),Z3850,Z5259⟩,⟨⟨(R u29 Z1555 29),(R Z7382 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2763,Z4278,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z7617 u64 64),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u103 Z2816 103),Z4366⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5604,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R (R Z1976 u70 70) u104 104),Z3208,Z4702⟩,⟨⟨Z1042,Z5775,Z1042,Z1042⟩,(R u45 Z2331 45),Z3531,Z5179⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),(R Z6801 u68 68),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u113 Z2550 113),Z4126,Z5302⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5507 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u106 Z1753 106),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2866 u24 24) u64 64),Z4467⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5644 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u106 Z2176 106),Z3298,Z5067⟩,⟨⟨(R Z1146 u70 70),Z5812,(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u45 Z2383 45),Z3645,Z5208⟩,⟨⟨(R u93 Z1486 93),(R (R Z6857 u68 68) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2602 113),Z4183,Z5334⟩⟩,⟨⟨⟨(R u12 Z460 12),Z5536,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1829,Z2979,Z4535⟩,⟨⟨Z906,Z5693,Z906,Z906⟩,Z2231,Z3333,Z5104⟩,⟨⟨(R u88 Z1240 88),(R (R Z5867 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2440,Z3758,Z5235⟩,⟨⟨(R u29 Z1510 29),(R (R Z7030 u64 64) u70 70),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2708 113),(R (R Z4243 u60 60) u124 124),(R (R Z5387 u60 60) u124 124)⟩⟩,⟨⟨⟨Z550,(R (R Z5578 u60 60) u124 124),Z550,Z550⟩,(R u109 Z1905 109),(R Z3046 u124 124),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z985,Z5723,Z985,Z985⟩,(R u45 Z2303 45),Z3455,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R Z1357 u92 92),(R (R Z6572 u99 99) u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2506 113),Z3861,(R (R Z5265 u60 60) u124 124)⟩,⟨⟨(R u29 Z1566 29),(R Z7500 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2772,Z4296,Z5430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5440 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1583 93),(R Z7540 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2777,Z4314⟩,⟨⟨(R Z560 u76 76),(R (R Z5584 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1936,(R u109 (R u93 Z3147 93) 109),Z4619⟩,⟨⟨Z993,Z5741,Z993,Z993⟩,(R u109 Z2316 109),Z3463,Z5144⟩,⟨⟨(R u28 Z1370 28),(R (R Z6600 u64 64) u99 99),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u113 Z2514 113),Z3875,(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5478 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7734 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2823 103),Z4402⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5614 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R u103 (R (R Z2028 u71 71) u99 99) 103) u104 104),Z3237,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u93 Z1082 93),Z5785,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2339 45),Z3613,Z5185⟩,⟨⟨(R u29 Z1470 29),(R (R Z6839 u68 68) u99 99),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2555 113),Z4147,Z5308⟩⟩,⟨⟨⟨Z266,Z5517,Z266,Z266⟩,⟨Z1818,(R (R Z7807 u64 64) u104 104),Z1818,Z1818⟩,(R u88 Z2875 88),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5651 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u106 Z2183 106),Z3306,Z5072⟩,⟨⟨(R u88 Z1183 88),Z5855,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u45 Z2398 45),Z3677,(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R u93 Z1493 93),(R (R Z6868 u64 64) u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2616 113),Z4198,Z5343⟩⟩,⟨⟨⟨(R u106 Z503 106),Z5541,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1835,(R u106 Z2992 106),Z4551⟩,⟨⟨Z934,(R (R Z5702 u60 60) u124 124),Z934,Z934⟩,Z2242,Z3351,Z5113⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R (R Z6026 u64 64) u68 68),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,(R (R Z2460 u16 16) u64 64),Z3763,(R (R Z5244 u60 60) u124 124)⟩,⟨⟨(R u93 Z1532 93),(R (R Z7157 u64 64) u71 71),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2734,Z4252,(R (R Z5409 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5448,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1593 93),(R Z7551 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2782,Z4336⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5589,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,Z1943,(R Z3181 u64 64),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R u28 Z1003 28),(R (R Z5747 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u109 Z2320 109),Z3489,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R Z1409 u92 92),(R (R Z6628 u64 64) u104 104),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2518 113),Z3880,(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7742 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2832 103),Z4434⟩,⟨⟨(R Z695 u16 16),(R (R Z5622 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2044,Z3259,Z4731⟩,⟨⟨(R Z1117 u24 24),(R (R Z5804 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 (R u106 Z2360 106) 109),Z3618,(R (R Z5191 u60 60) u124 124)⟩,⟨⟨(R u29 Z1474 29),(R (R Z6847 u64 64) u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2575,Z4167,Z5316⟩⟩,⟨⟨⟨Z314,Z5521,Z314,Z314⟩,Z1822,(R Z2887 u104 104),Z4511⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5658,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u106 Z2187 106),Z3314,Z5088⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5859,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3722,Z5226⟩,⟨⟨(R u29 Z1502 29),(R (R Z6880 u64 64) u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2670,Z4215,Z5364⟩⟩,⟨⟨⟨Z512,Z5557,Z512,Z512⟩,(R (R Z1865 u99 99) u104 104),(R Z3023 u60 60),Z4599⟩,⟨⟨Z960,Z5712,Z960,Z960⟩,(R u106 Z2269 106),Z3375,Z5121⟩,⟨⟨(R u93 Z1287 93),(R Z6540 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u80 Z2474 80),Z3829,Z5253⟩,⟨⟨(R u93 Z1536 93),(R Z7277 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2750,Z4266,(R (R Z5416 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5455,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7563 u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2787,Z4354⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5599,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,(R (R Z1972 u70 70) u104 104),Z3205,Z4692⟩,⟨⟨(R u88 Z1016 88),(R (R Z5751 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u109 Z2326 109),Z3501,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u28 Z1414 28),(R Z6793 u68 68),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u49 Z2530 49),Z3886,Z5299⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5503 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1737 u42 42),(R Z7762 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2843,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z5640 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 (R u106 Z2115 106) 109),Z3292,Z5060⟩,⟨⟨(R u88 Z1122 88),Z5809,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 Z2364 109),Z3633,Z5204⟩,⟨⟨(R u29 Z1483 29),(R (R Z6851 u68 68) u99 99),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2588 49),Z4175,(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5530,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1826,Z2946,Z4529⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5669 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2211,Z3321,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u88 Z1236 88),(R (R Z5863 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u109 (R u103 Z2423 103) 109),Z3739,(R (R Z5232 u60 60) u124 124)⟩,⟨⟨(R u29 Z1507 29),(R (R Z7000 u64 64) u70 70),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2678 u124 124),Z4234,(R (R Z5370 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z522 12),Z5575,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R Z1870 u68 68) u104 104),Z3043,Z4608⟩,⟨⟨Z979,Z5720,Z979,Z979⟩,(R (R Z2293 u76 76) u124 124),Z3434,Z5127⟩,⟨⟨(R Z1354 u92 92),(R Z6566 u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2493 49),Z3852,Z5262⟩,⟨⟨(R u29 Z1556 29),(R Z7493 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2764,Z4280,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5461 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1647 88),(R Z7622 u64 64),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2818,Z4378⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5605 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R u103 (R Z2024 u99 99) 103) u104 104),Z3209,(R (R Z4711 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2332 45),Z3536,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z1425 12) 28),(R (R Z6805 u64 64) u68 68),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u113 Z2551 113),Z4130,(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5508,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u106 Z1755 106),(R Z7776 u99 99),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2867,Z4469⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5647 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u106 Z2177 106),Z3299,Z5068⟩,⟨⟨Z1148,(R (R Z5814 u60 60) u124 124),Z1148,Z1148⟩,(R u45 Z2385 45),Z3649,Z5211⟩,⟨⟨(R u93 Z1487 93),(R (R Z6858 u68 68) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2603 113),Z4186,Z5335⟩⟩,⟨⟨⟨(R u12 Z471 12),Z5537,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1830,(R u106 Z2982 106),Z4538⟩,⟨⟨Z920,Z5694,Z920,Z920⟩,(R Z2236 u99 99),Z3335,Z5106⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5869 u60 60) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R Z2456 u64 64),Z3759,Z5236⟩,⟨⟨(R u93 Z1527 93),(R (R Z7087 u71 71) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2713 113),(R (R Z4244 u60 60) u124 124),Z5388⟩⟩,⟨⟨⟨Z551,Z5579,Z551,Z551⟩,(R u109 Z1906 109),(R Z3047 u124 124),Z4614⟩,⟨⟨Z986,Z5724,Z986,Z986⟩,(R u45 Z2312 45),Z3456,Z5137⟩,⟨⟨Z1358,(R Z6574 u99 99),Z1358,Z1358⟩,(R u113 Z2507 113),Z3866,Z5266⟩,⟨⟨(R u29 Z1567 29),(R Z7523 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2773,Z4298,Z5431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1590 93),(R Z7542 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2778,Z4326⟩,⟨⟨(R Z561 u76 76),(R (R Z5585 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1937,(R u109 (R u93 Z3150 93) 109),Z4620⟩,⟨⟨(R u28 Z997 28),Z5742,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u109 Z2317 109),Z3464,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨Z1406,(R Z6602 u104 104),Z1406,Z1406⟩,(R u113 Z2515 113),Z3877,Z5279⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5494,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7735 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u103 Z2827 103),Z4418⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u103 (R (R Z2029 u71 71) u99 99) 103),Z3242,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 (R u106 Z2356 106) 109),Z3614,Z5186⟩,⟨⟨(R u29 Z1471 29),(R (R Z6840 u68 68) u104 104),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2556 113),Z4151,Z5309⟩⟩,⟨⟨⟨Z267,(R (R Z5518 u60 60) u124 124),Z267,Z267⟩,⟨Z1819,(R (R Z7811 u64 64) u104 104),Z1819,Z1819⟩,(R u88 Z2879 88),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u106 Z2184 106),(R Z3311 u124 124),Z5084⟩,⟨⟨(R Z1200 u71 71),Z5856,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R u109 Z2409 109),Z3699,Z5220⟩,⟨⟨(R u93 Z1494 93),(R Z6869 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2628,Z4206,(R (R Z5349 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u106 Z504 106),(R (R Z5548 u60 60) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1836,(R Z2994 u124 124),Z4552⟩,⟨⟨Z936,(R (R Z5705 u60 60) u124 124),Z936,Z936⟩,(R u12 Z2249 12),Z3352,Z5114⟩,⟨⟨(R u88 Z1249 88),(R Z6534 u99 99),(R u88 Z1249 88),(R u88 Z1249 88)⟩,(R (R Z2461 u16 16) u64 64),Z3764,Z5245⟩,⟨⟨(R u93 Z1533 93),(R (R Z7166 u64 64) u71 71),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2747,Z4254,(R (R Z5412 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5451 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1594 93),Z7552,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2783,Z4349⟩,⟨⟨(R u12 Z569 12),(R (R Z5595 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1945,(R Z3182 u64 64),Z4687⟩,⟨⟨(R u28 Z1004 28),Z5748,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 Z2321 109),Z3491,Z5159⟩,⟨⟨(R Z1410 u92 92),(R (R (R Z6730 u64 64) u68 68) u70 70),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2519 113),Z3881,Z5283⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5499,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1712,(R (R Z7747 u64 64) u104 104),Z1712,Z1712⟩,(R u103 Z2833 103),Z4435⟩,⟨⟨(R Z722 u70 70),Z5623,(R Z722 u70 70),(R Z722 u70 70)⟩,Z2047,Z3260,Z4732⟩,⟨⟨(R Z1118 u24 24),Z5806,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 (R u106 Z2361 106) 109),Z3619,Z5192⟩,⟨⟨(R u29 Z1475 29),(R (R (R Z6848 u68 68) u99 99) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2578 49),Z4170,Z5318⟩⟩,⟨⟨⟨Z317,Z5526,Z317,Z317⟩,Z1823,(R u49 Z2907 49),Z4517⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5659,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u106 Z2188 106),(R Z3315 u124 124),Z5091⟩,⟨⟨(R u88 Z1232 88),(R (R Z5860 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u109 Z2420 109),Z3724,Z5229⟩,⟨⟨(R u29 Z1503 29),(R (R Z6951 u70 70) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2675 u124 124),Z4219,Z5367⟩⟩,⟨⟨⟨(R u12 Z513 12),Z5572,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R (R Z1866 u68 68) u99 99) u104 104),Z3037,Z4600⟩,⟨⟨Z962,(R (R Z5714 u60 60) u124 124),Z962,Z962⟩,(R u106 Z2270 106),Z3382,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R u93 Z1293 93),Z6541,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u80 Z2477 80),Z3830,(R (R Z5255 u60 60) u124 124)⟩,⟨⟨Z1553,(R Z7312 u104 104),Z1553,Z1553⟩,Z2754,Z4270,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z7611 u64 64) u104 104),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2796,(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5602,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,(R (R Z1974 u70 70) u104 104),Z3206,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R u88 Z1022 88),Z5752,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 Z2328 109),Z3505,Z5163⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),(R (R Z6798 u68 68) u104 104),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R u49 Z2532 49),Z4123,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u106 Z1749 106),(R (R Z7769 u99 99) u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R (R Z2862 u24 24) u64 64),Z4463⟩,⟨⟨(R Z776 u71 71),Z5641,(R Z776 u71 71),(R Z776 u71 71)⟩,(R u109 Z2121 109),Z3293,Z5062⟩,⟨⟨(R u88 Z1132 88),Z5810,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u109 Z2365 109),Z3641,(R (R Z5205 u60 60) u124 124)⟩,⟨⟨(R u93 Z1484 93),(R (R (R Z6855 u64 64) u68 68) u99 99),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2589 49),(R (R Z4178 u60 60) u124 124),Z5325⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5532,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1827,(R (R Z2970 u42 42) u60 60),Z4531⟩,⟨⟨Z883,Z5675,Z883,Z883⟩,Z2212,Z3328,Z5100⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5864,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,(R u109 Z2424 109),Z3741,Z5233⟩,⟨⟨(R u29 Z1508 29),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2679 u124 124),Z4235,Z5372⟩⟩,⟨⟨⟨Z531,Z5576,Z531,Z531⟩,Z1871,Z3044,(R (R Z4609 u60 60) u124 124)⟩,⟨⟨Z980,Z5721,Z980,Z980⟩,(R u45 Z2297 45),Z3451,Z5129⟩,⟨⟨(R Z1355 u92 92),(R Z6568 u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2497 49),Z3854,Z5263⟩,⟨⟨(R u29 Z1557 29),Z7495,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2768,Z4290,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z7626 u64 64),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R u103 Z2819 103),Z4379⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5606,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R u103 (R (R Z2025 u71 71) u99 99) 103) u104 104),(R Z3232 u64 64),Z4714⟩,⟨⟨(R u93 Z1070 93),Z5778,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2333 45),Z3540,Z5181⟩,⟨⟨(R u28 (R u12 Z1427 12) 28),(R Z6812 u68 68),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,(R u113 Z2552 113),Z4134,Z5305⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5510,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u106 Z1758 106),(R (R Z7781 u64 64) u99 99),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2868,Z4470⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5648,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u106 Z2178 106),Z3300,Z5069⟩,⟨⟨Z1167,(R (R Z5815 u60 60) u124 124),Z1167,Z1167⟩,(R u45 Z2386 45),Z3651,Z5213⟩,⟨⟨(R u93 Z1489 93),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2605 113),Z4187,Z5336⟩⟩,⟨⟨⟨Z491,Z5538,Z491,Z491⟩,Z1831,(R u106 Z2989 106),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z5695 u60 60) u124 124),Z926,Z926⟩,(R Z2237 u99 99),Z3337,Z5109⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5870 u60 60) u124 124),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,(R Z2457 u16 16),Z3760,Z5238⟩,⟨⟨(R u93 Z1528 93),(R (R Z7094 u64 64) u71 71),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2719 113),Z4248,Z5403⟩⟩,⟨⟨⟨Z555,Z5580,Z555,Z555⟩,(R u109 (R u103 Z1911 103) 109),(R u45 (R u29 Z3115 29) 45),Z4615⟩,⟨⟨Z989,Z5738,Z989,Z989⟩,(R u109 Z2313 109),Z3458,Z5139⟩,⟨⟨(R Z1359 u92 92),(R Z6576 u99 99),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2509 113),Z3868,Z5267⟩,⟨⟨(R u29 Z1568 29),(R Z7530 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2774,(R (R Z4302 u60 60) u124 124),Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5442,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1591 93),(R Z7543 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2780,Z4334⟩,⟨⟨(R Z562 u76 76),Z5586,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1939,(R u109 (R u93 Z3151 93) 109),Z4679⟩,⟨⟨(R u28 Z998 28),(R (R Z5744 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2318 109),Z3465,Z5146⟩,⟨⟨(R Z1407 u92 92),(R Z6604 u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2516 113),Z3878,Z5280⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7740 u64 64) u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2829 103),Z4422⟩,⟨⟨Z671,Z5619,Z671,Z671⟩,Z2041,Z3246,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z1095,(R (R Z5787 u60 60) u124 124),Z1095,Z1095⟩,(R u109 Z2357 109),Z3615,(R (R Z5187 u60 60) u124 124)⟩,⟨⟨(R u29 Z1472 29),(R Z6841 u68 68),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2557 113),Z4154,(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5519,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1820,(R (R Z7817 u64 64) u104 104),Z1820,Z1820⟩,(R u88 Z2881 88),Z4507⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5654,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u106 Z2185 106),(R Z3312 u124 124),(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u88 Z1228 88),(R (R Z5857 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u109 (R u103 Z2410 103) 109),Z3718,Z5221⟩,⟨⟨(R u93 Z1499 93),(R (R Z6873 u64 64) u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2647,Z4211,Z5350⟩⟩,⟨⟨⟨(R u106 Z505 106),Z5554,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1837,Z2999,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z957,(R (R Z5706 u60 60) u124 124),Z957,Z957⟩,(R u12 Z2251 12),Z3359,Z5116⟩,⟨⟨Z1254,(R Z6536 u99 99),Z1254,Z1254⟩,(R u80 Z2468 80),Z3826,Z5246⟩,⟨⟨(R u93 Z1534 93),(R Z7207 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2748,Z4258,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1595 93),(R Z7556 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2784,Z4350⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5596,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,Z1948,Z3195,Z4689⟩,⟨⟨Z1005,Z5749,Z1005,Z1005⟩,(R u109 Z2322 109),Z3496,Z5160⟩,⟨⟨(R Z1411 u92 92),(R (R (R Z6747 u64 64) u68 68) u71 71),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2521 113),Z3882,Z5284⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5500 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1735,(R Z7753 u64 64),Z1735,Z1735⟩,Z2835,Z4436⟩,⟨⟨Z724,Z5638,Z724,Z724⟩,(R Z2107 u42 42),Z3261,Z5058⟩,⟨⟨(R Z1119 u24 24),Z5807,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 (R u106 Z2362 106) 109),Z3620,Z5194⟩,⟨⟨(R u29 Z1476 29),(R (R Z6849 u68 68) u99 99),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2586 49),Z4171,Z5321⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z5528,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,Z1824,(R u113 Z2921 113),Z4518⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5660 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2189,(R Z3316 u124 124),Z5093⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5861 u60 60) u124 124),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u109 Z2421 109),Z3733,Z5230⟩,⟨⟨(R u29 Z1504 29),(R (R Z6958 u64 64) u70 70),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2676 u124 124),Z4230,Z5368⟩⟩,⟨⟨⟨(R u12 Z518 12),Z5573,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R (R Z1867 u68 68) u99 99) u104 104),Z3038,Z4602⟩,⟨⟨Z967,Z5716,Z967,Z967⟩,Z2273,Z3385,Z5125⟩,⟨⟨Z1307,Z6542,Z1307,Z1307⟩,(R u80 Z2480 80),Z3842,Z5258⟩,⟨⟨(R u29 Z1554 29),(R (R Z7376 u64 64) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2762,Z4274,Z5418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5459,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1641 88),Z7615,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2815,Z4362⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5603,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,(R Z1975 u70 70),Z3207,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z5758 u60 60) u124 124),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,Z2329,Z3528,Z5164⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),(R Z6800 u68 68),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u113 Z2549 113),Z4124,Z5301⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5506 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u106 Z1752 106),(R (R Z7770 u99 99) u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2864 u24 24) u64 64),Z4465⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5642,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u106 Z2171 106),Z3294,Z5064⟩,⟨⟨(R u88 Z1134 88),(R (R Z5811 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2382,Z3642,Z5206⟩,⟨⟨(R u93 Z1485 93),(R (R Z6856 u68 68) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2591 49),(R (R Z4179 u60 60) u124 124),Z5328⟩⟩,⟨⟨⟨Z459,Z5533,Z459,Z459⟩,Z1828,(R u106 Z2978 106),Z4534⟩,⟨⟨Z894,(R (R Z5677 u60 60) u124 124),Z894,Z894⟩,Z2225,Z3331,Z5103⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5866 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2435,Z3756,Z5234⟩,⟨⟨(R u29 Z1509 29),(R (R Z7021 u64 64) u70 70),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2680 u124 124),Z4239,(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨Z538,Z5577,Z538,Z538⟩,(R u109 (R u103 Z1899 103) 109),Z3045,(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z984,(R (R Z5722 u60 60) u124 124),Z984,Z984⟩,(R u45 Z2298 45),Z3452,Z5132⟩,⟨⟨(R Z1356 u92 92),(R (R Z6570 u99 99) u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2502 49),Z3857,Z5264⟩,⟨⟨(R u29 Z1565 29),Z7496,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2769,Z4294,(R (R Z5428 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5470 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7629 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u103 Z2821 103),Z4386⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5607,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R u103 (R (R Z2026 u71 71) u99 99) 103) u104 104),(R Z3234 u64 64),Z4715⟩,⟨⟨(R u93 Z1076 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2337 45),Z3589,Z5182⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),(R Z6813 u68 68),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R u113 Z2553 113),Z4143,Z5306⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5512,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1761,(R Z7797 u104 104),Z1761,Z1761⟩,(R u88 Z2870 88),Z4471⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5649,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R u106 Z2180 106),Z3304,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R Z1170 u24 24),Z5816,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u45 Z2394 45),Z3672,Z5217⟩,⟨⟨(R u93 Z1490 93),(R Z6863 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2612 113),Z4188,(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u106 Z492 106),(R (R Z5539 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1833,Z2990,Z4546⟩,⟨⟨Z927,Z5696,Z927,Z927⟩,Z2238,Z3339,Z5110⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5872 u60 60) u124 124),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R (R Z2458 u16 16) u64 64),Z3761,Z5241⟩,⟨⟨(R u93 Z1530 93),(R (R Z7136 u64 64) u71 71),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2720 113),Z4250,(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨Z556,(R (R Z5581 u60 60) u124 124),Z556,Z556⟩,(R u109 (R u103 Z1912 103) 109),(R u45 (R u29 Z3121 29) 45),Z4616⟩,⟨⟨(R u28 Z991 28),Z5739,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u109 Z2314 109),Z3460,Z5142⟩,⟨⟨Z1360,(R (R Z6598 u64 64) u99 99),Z1360,Z1360⟩,(R u113 Z2510 113),Z3873,Z5271⟩,⟨⟨(R u29 Z1569 29),(R (R Z7531 u99 99) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2775,Z4306,Z5434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18090 ok18090)
