import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 140748494929956) (lf 57349)) (node (lf 131403519221927) (lf 1080980471888609364) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960662733) (lf 7822338321638029361206) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639725) (lf 138004547862616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2751537159) (lf 3473761) (lf 936856486444400708) (lf 2751537159)) (node (lf 93694038668630720082395158) (lf 963880277192015912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 1135017065582428232) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 140746615881736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283269) (lf 116553870016547) (lf 1153055658313941062) (lf 117110136283269)) (node (lf 4362592311) (lf 7896125292435443646508) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 1130531058946473992) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538391) (lf 140748629590054) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88859811120682653817520134) (lf 1135007172595253302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 9298239972726016966702) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 140754334023716) (lf 7449927751) (lf 7449927751)) (node (lf 141304358953199) (lf 7674593214670058078230) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204359) (lf 3359035) (lf 140749300875302) (lf 1204359)) (node (lf 131953275027628) (lf 131948912312387) (lf 131953275027628) (lf 131953275027628)) (node (lf 183625824469062) (lf 963880277192015936) (lf 183625824469062) (lf 183625824469062)) (node (lf 9298226494919463764140) (lf 1130538762373087342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 3244397) (lf 129754184122456) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1080981565829988392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1144026463994642508) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 1062946278478807052) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237129) (lf 878300894926897196) (lf 1153056760375722092) (lf 1237129)) (node (lf 1441187619047702584) (lf 1144008871808598060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 1130533258238197772) (lf 827427) (lf 827427)) (node (lf 9372063017957968363702) (lf 140749837549624) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 31338833158153) (lf 13087014976) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 1080962874132135988) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227529) (lf 138002669371472) (lf 62129454227529) (lf 62129454227529)) (node (lf 1157564759124410608) (lf 1098975076168925206) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7674737338654227218470) (lf 4630683653)) (node (lf 64325255864357) (lf 138555109433468) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 136353669611584) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 1153012773199069192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11678113926) (lf 3277175) (lf 1153030368606601272) (lf 11678113926)) (node (lf 136351858475188) (lf 7895990184446622285868) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287348821) (lf 9372026969911710318676) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101521842143284) (lf 747680011045355542) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 19193643030) (lf 1080959579020197934) (lf 19193643030) (lf 19193643030)) (node (lf 46734412128261) (lf 819750796135940142) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 138005085012084) (lf 1925315) (lf 1925315)) (node (lf 9445854497302812360888) (lf 17181032536) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11068316684945203691532) (lf 918844288233209928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560226109437932765320) (lf 9298077846437966217268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 1130538758749208632) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1071947978161979430) (lf 4764803079)) (node (lf 103915996881045) (lf 954862082686615592) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 139654620758080) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792527921232) (lf 882780299661443080) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 8560226106682844512324) (lf 10182981059645083369476)) (node (lf 2056363) (lf 7527091331768779194412) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 138555109113952) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513076) (lf 891802895702868004) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88255274414894044227608610) (lf 98962489499700) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 9298077843139431333934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 140754333892628) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675216444) (lf 1044931880506163220) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6936768500368374268044) (lf 112163273048140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 9372026952319524274228) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 138001997561926) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155655) (lf 3506477) (lf 1153052357497307172) (lf 155655)) (node (lf 96218744414351) (lf 1135023662652096579) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 954863183003811894) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 17180876888) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9740205152082650513412) (lf 3162467) (lf 108863463030854) (lf 9740205152082650513412)) (node (lf 101717107957927) (lf 1135017065582231592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 8855392030659290234956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419117745) (lf 1153052355618258952) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5838921751) (lf 10939531304) (lf 140751447720016) (lf 5838921751)) (node (lf 4228309039) (lf 8855392013067104190508) (lf 4228309039) (lf 4228309039)) (node (lf 2072797) (lf 1130538755527983112) (lf 2072797) (lf 2072797)) (node (lf 140204444672183) (lf 114361021612112) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005875298439) (lf 109955995140131) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874311) (lf 9372080992216517935150) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663)) (node (lf 140204310388959) (lf 8781397859094644441110) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335435) (lf 3375425) (lf 8560118003799113007142) (lf 1335435)) (node (lf 1466419) (lf 138549404860512) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 1135017065582231616) (lf 7583965261) (lf 7583965261)) (node (lf 7584211047) (lf 675618018558132232) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 140753059053672) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 16643784744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1135043459230433356) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 1153022669072302092) (lf 2007157) (lf 2007157))) (node (node (lf 1515669) (lf 954857689941966892) (lf 1515669) (lf 1515669)) (node (lf 1597507) (lf 1135043457082949676) (lf 1597507) (lf 1597507)) (node (lf 942147) (lf 140754333827084) (lf 942147) (lf 942147)) (node (lf 9372058511608756486326) (lf 936857583674327110) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400875) (lf 16643522595) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 7527172400960118521908) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040680) (lf 138004682637422) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 141304157634800) (lf 7674737329858134196246) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 8781541983078813581350) (lf 11074084997)) (node (lf 93091568025198314593337380) (lf 1144052854756982908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131955422757064) (lf 1080981565829988416) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372026984762366017710) (lf 96766150770696) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18254266380) (lf 3187075) (lf 140749837107256) (lf 18254266380)) (node (lf 1007679) (lf 9371729710346070769708) (lf 1007679) (lf 1007679)) (node (lf 12691792317210438565960) (lf 1080981565830070358) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576213) (lf 891795199121473558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 1144009973803499566) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 954858784151830574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1130494775867523092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153058410180968632) (lf 792716007721582612) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11068532865973856010252) (lf 963880284506996808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 9298113875234985246772) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 936856482887630916) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211529) (lf 891809494249029668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 1153051258119880742) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 900819985864507432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 8855355999663247949896) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107185) (lf 891787498916200456) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408787) (lf 117660831105059) (lf 140750642413636) (lf 14295408787)) (node (lf 4362575917) (lf 918828887084367916) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130480481410842632) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 1071946880798015524) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499013) (lf 1144013272338382900) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 1117009267498057774) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 1130511268676403222) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719037) (lf 9002839851673342902292) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8707709974640019669132) (lf 1080976073842098252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 918834384642506806) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1130537660177088582) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473695) (lf 7674737337554715590692) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 891809494383247398) (lf 548883)) (node (lf 7010555477762724118670) (lf 117660831187030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 1080963973644025910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1138699) (lf 3309923) (lf 1098987172541661254) (lf 1138699)) (node (lf 135802102669479) (lf 136353132675112) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 963882476886474828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107209818288) (lf 792716007184711692) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282159239) (lf 131954482479144) (lf 1108015258624950360) (lf 12282159239)) (node (lf 8523341871) (lf 963864884700430380) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 1130494775330652172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310421719) (lf 130853696028782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1035927981061849222) (lf 112155286855744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 819754094670823476) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130533259983028262) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099733975230) (lf 828759098526203926) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3506497) (lf 7305793449980110340134) (lf 1089541)) (node (lf 16308936883) (lf 139648916504672) (lf 16308936883) (lf 16308936883)) (node (lf 7584096337) (lf 112156629106752) (lf 7584096337) (lf 7584096337)) (node (lf 8523735147) (lf 792723703497785352) (lf 8523735147) (lf 8523735147))) (node (node (lf 11610988677) (lf 3482023) (lf 140753864360052) (lf 11610988677)) (node (lf 31339772813353) (lf 1135039055815114792) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 9298122900026426048596) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329300565) (lf 675621317495668756) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1220749) (lf 136350985904172) (lf 1220749) (lf 1220749)) (node (lf 680003) (lf 7822230230848925761582) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 16845766798) (lf 1990885) (lf 1990885)) (node (lf 141303956300009) (lf 1071965572495687750) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15772000427) (lf 138546787123235) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1117002670830846004) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960214593576) (lf 1130511270958104632) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3219847) (lf 140747555405846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 936839987864404006) (lf 13221601413)) (node (lf 99517816152213) (lf 954857684640038952) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 131948912312384) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 140749300629512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 3416479) (lf 1153051259327840312) (lf 12013707411)) (node (lf 1548467) (lf 7822230229749414133804) (lf 1548467) (lf 1548467)) (node (lf 1549291054346960968) (lf 1117024663345430614) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104933028021) (lf 1062931984961863702) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368227) (lf 107214463828020) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 136351119310894) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1130512368053829652) (lf 7047258181) (lf 7047258181)) (node (lf 2072827) (lf 7231871355800711905300) (lf 2072827) (lf 2072827))) (node (node (lf 103915728511141) (lf 136352865214536) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772262603) (lf 1117010367412355124) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 1130531062973005892) (lf 7315742795) (lf 7315742795)) (node (lf 3244301) (lf 1062946280089419812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 936849889374634040) (lf 10134610055)) (node (lf 9002857885867424645268) (lf 109955995140136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 8855392028460266979400) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363537) (lf 936823495189987336) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1482901) (lf 107214463729704) (lf 1153055658179723332) (lf 1482901)) (node (lf 8389107757) (lf 1080958476085624876) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130494775062216712) (lf 1810525) (lf 1810525)) (node (lf 65428660084791) (lf 882796795959738406) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1026915284114751620) (lf 918834384642531382) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 1117010367009701934) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513900345000124) (lf 140747421188116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1360147563759878182) (lf 1135019269370642508) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 114912724082885) (lf 1080963973643763766) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 138002668650576) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195173) (lf 936838888352776228) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 1062946280223637542) (lf 1204357)) (node (lf 8781505959783715618958) (lf 1135024762163740739) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449698375) (lf 9298239977124063477814) (lf 7449698375) (lf 7449698375)) (node (lf 9298240007368016167116) (lf 1130537662727225452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 3260777) (lf 1062963873080770640) (lf 13624254603)) (node (lf 105015642742935) (lf 1080980466318344232) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 9371909871923351961676) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 6789149493632830849036) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 138549404860456) (lf 9076861061328427384936) (lf 963870385950048390)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769360) (lf 1130512367516958732) (lf 193520556769360) (lf 193520556769360)) (node (lf 140204310323383) (lf 891813890819145784) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57727112241189) (lf 116561319460928) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 918833285130879028) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 140754334040102) (lf 16577781959) (lf 16577781959)) (node (lf 141304359002353) (lf 96767090294806) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8707745999584586399782) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 1135039058432458864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 1144026463994478656) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1153011673687425032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95667109314694) (lf 3309941) (lf 9002893914660080746552) (lf 95667109314694)) (node (lf 12416639157) (lf 6641611587432091074604) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 1135023662652194900) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936101522781798484) (lf 891794099609845780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14832279693) (lf 95668450885678) (lf 14832279693) (lf 14832279693)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 138002669092944) (lf 1990887) (lf 1990887)) (node (lf 141303956283577) (lf 1044949472289554512) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8633859947400709554314) (lf 139648916504640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 7896125296833490157620) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 1130531062167699512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 7231871364596804927524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 9002947947960004640806) (lf 7231862348606289805445)) (node (lf 134702859493557) (lf 95661806960680) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 136355548889152) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 9002839845076273135624) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 3539325) (lf 891820484265033796) (lf 1220629)) (node (lf 1564843) (lf 1116991675177533484) (lf 1564843) (lf 1564843)) (node (lf 1558312547454173258) (lf 1144050659156279382) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 139104664461525) (lf 747687707626749988) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29140078370853) (lf 918841538447507508) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1117002670428192814) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1130533258775068692) (lf 7315693605) (lf 7315693605)) (node (lf 2072701) (lf 8781397857995132813332) (lf 2072701) (lf 2072701))) (node (node (lf 130304812916909) (lf 954875284275494988) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 1135006070466150452) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787)) (node (lf 3195157) (lf 8560118002699601379364) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 1098979475960266808) (lf 13355901063)) (node (lf 65424767508519) (lf 16643522600) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 1117010368754532424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1062924286098604040) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670933) (lf 109964249595944) (lf 1071965570348023878) (lf 14295670933)) (node (lf 1548461) (lf 7822320301741961707564) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 1130512367248523272) (lf 6241820749) (lf 6241820749)) (node (lf 13798732086116386390102) (lf 1044926382545371174) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 963877534855512118) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 136351119573038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 1130538756467507222) (lf 7986815079) (lf 7986815079)) (node (lf 69826975227967) (lf 7674584207470803320854) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 97318524510351) (lf 963886874261880899) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 7896107283534492270646) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 1130537660848177232) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162407) (lf 9002947946860493013028) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 1153049058962374692) (lf 155653)) (node (lf 105015240155279) (lf 136353670258772) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 8855355989767643299894) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 138004682096728) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 4899020807) (lf 3490145) (lf 1062957276011003972) (lf 4899020807)) (node (lf 93696104730989123407855654) (lf 109957605818408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1144024264971386952) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419314385) (lf 1153049057083326472) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237015) (lf 116561319460904) (lf 1044949469739286608) (lf 1237015)) (node (lf 4362592303) (lf 918828888426643500) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 1130533257969762312) (lf 1810645) (lf 1810645)) (node (lf 136905775538359) (lf 101166882078776) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811120685952352403462) (lf 1135007169977540662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9372026949020989390894) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 138000521805862) (lf 7449927719) (lf 7449927719)) (node (lf 141304358953151) (lf 747680007421476886) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335431) (lf 3391803) (lf 7231952430489609371686) (lf 1335431)) (node (lf 131953275027628) (lf 131954482479200) (lf 131953275027628) (lf 131953275027628)) (node (lf 183625824419910) (lf 109957605818432) (lf 183625824419910) (lf 183625824419910)) (node (lf 9298240007367613317292) (lf 140754334629998) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3020005387) (lf 3260781) (lf 134152230699096) (lf 3020005387)) (node (lf 9076653869361651925158) (lf 136353803845672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1117024662674341964) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1098975075497836556) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515671) (lf 819749701120606252) (lf 1153055660998295662) (lf 1515671)) (node (lf 175926223028284) (lf 1117024660526858284) (lf 175926223028284) (lf 175926223028284)) (node (lf 942183) (lf 1130534357749841932) (lf 942183) (lf 942183)) (node (lf 9372063017957968232630) (lf 891820487888912452) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 57728185999397) (lf 131952334995520) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 136351521964084) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 16845766744) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304291885304) (lf 1107982275423682582) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 891803991590617126) (lf 4630814725)) (node (lf 64325255864341) (lf 138555109113923) (lf 64325255864341) (lf 64325255864341)) (node (lf 7584096337) (lf 1135023662652096576) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485231) (lf 828759097586679816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435924489) (lf 3309943) (lf 1153035866164822072) (lf 5435924489)) (node (lf 516157) (lf 8855220876281263800364) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 1135043459767304276) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104933028083) (lf 96767090737174) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2342974) (lf 136351120121902) (lf 2342974) (lf 2342974)) (node (lf 97926681115943860034904130) (lf 1116992774823395374) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 138005219229814) (lf 1925283) (lf 1925283)) (node (lf 1153058410315284664) (lf 1108015260235645036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11068532865973856059428) (lf 954873077803057187) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 954862083492184116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465828) (lf 140754334187576) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 140748629147686) (lf 2617434119)) (node (lf 134702859460773) (lf 98962489376808) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 1144052852273938496) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 8560172030501967134728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039680132456452) (lf 3473791) (lf 1153035866970128452) (lf 1243039680132456452)) (node (lf 1126004373065187498) (lf 7822239236948668891180) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827027) (lf 139654620758112) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 936838891976654884) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88255274378863047984037892) (lf 107214464090164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 9371864819434403758126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1130494776001740822) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050138345532) (lf 140749300727828) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8707709976289488486564) (lf 1080976068271767587) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 1135043457619820596) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1130531063107223622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359007) (lf 882795692824231972) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3457327) (lf 1153055656032239652) (lf 286727)) (node (lf 131403384971431) (lf 1135023667417153620) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 8855392018564662329398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 17181925464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13490004103) (lf 3195235) (lf 1044943977013116998) (lf 13490004103)) (node (lf 135802102669491) (lf 1144024264971190312) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 1117009269511323724) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014928) (lf 1153055654153191432) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777044238822162438) (lf 13087014952) (lf 1153049061915164752) (lf 10256777044238822162438)) (node (lf 516151) (lf 1117009267363840044) (lf 516151) (lf 516151)) (node (lf 17114587351) (lf 140754333794312) (lf 17114587351) (lf 17114587351)) (node (lf 136905775440087) (lf 11812323416) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 819750800901554310) (lf 109955995164736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 819754092523339828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1130517866820010022) (lf 16040927463) (lf 16040927463)) (node (lf 140204310388927) (lf 9002758787979561713686) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597579) (lf 3408193) (lf 8781478932684030279718) (lf 1597579)) (node (lf 3691421747) (lf 138546787385411) (lf 3691421747) (lf 3691421747)) (node (lf 663629) (lf 1144024264971190336) (lf 663629) (lf 663629)) (node (lf 8523751535) (lf 96766553817096) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 3375473) (lf 1099008063262589036) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 138546787385384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1144050658485190732) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 1062926485121859596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416360585) (lf 94568939520044) (lf 12416360585) (lf 12416360585)) (node (lf 565315) (lf 9372080991117006307372) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 137998776778774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300021) (lf 108861181329478) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3154485291) (lf 16644333632) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 7822320306140008218676) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 138005085290612) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162371) (lf 1153030366324899862) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 9002902911963730853926) (lf 13221568645)) (node (lf 93091568025196665124454420) (lf 1144052852273938499) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16107839692) (lf 136353803845696) (lf 16107839692) (lf 16107839692)) (node (lf 1080995317913796782) (lf 1044931879700856840) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18254266376) (lf 3219847) (lf 9003056044246666379320) (lf 18254266376)) (node (lf 417835) (lf 810742495222071340) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 136353803927638) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 936831195395260438) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 1144021519413788718) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 963865983540789294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 138000521658388) (lf 1876069) (lf 1876069)) (node (lf 2056315) (lf 6125057704176870785044) (lf 2056315) (lf 2056315))) (node (node (lf 97318390292645) (lf 109964249792584) (lf 97318390292645) (lf 97318390292645)) (node (lf 630859) (lf 9371900851529957670964) (lf 630859) (lf 630859)) (node (lf 1117024664621449416) (lf 1130517868833275972) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260681) (lf 936845490522816548) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3293529) (lf 1153055656166457382) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 100062001020968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 1117004871196311624) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419363561) (lf 8560181037701221892104) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 94568939094056) (lf 1153049061109858372) (lf 12147925139)) (node (lf 8389140541) (lf 954857684640202796) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 137998239858696) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 1107975677817045028) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 1144021519816441908) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 9298113871936450363438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933)) (node (lf 141304224522429) (lf 1153022669609173012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8707709976289488437388) (lf 136353132675139) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 954863182198341686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429645) (lf 1130538759688732742) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490079) (lf 891802892078989348) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 936845490657034278) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 1080981565829988419) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 136351656443958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 1130538761970434152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033271307) (lf 3178857) (lf 1107994371796418630) (lf 5033271307)) (node (lf 135802102669463) (lf 1135019264605519912) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 8855401037858544992332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445818464106941382832) (lf 792723703766220812) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429642887) (lf 16644333608) (lf 140753326932056) (lf 14429642887)) (node (lf 1040447) (lf 8855401020266358947884) (lf 1040447) (lf 1040447)) (node (lf 1585320401323098192) (lf 138000521592844) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310421687) (lf 135251742539894) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707295297670) (lf 112163272884288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 8855256909476329340980) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099197104318) (lf 882802294054748182) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3522881) (lf 7674728331454972461094) (lf 872488965)) (node (lf 12282388627) (lf 139646433230915) (lf 12282388627) (lf 12282388627)) (node (lf 794705) (lf 1080976068271767616) (lf 794705) (lf 794705)) (node (lf 69826438324271) (lf 6789140484234552836104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758472325) (lf 3178869) (lf 7305793459875714990136) (lf 13758472325)) (node (lf 35737953558569) (lf 138555109113896) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068439) (lf 9371909876321398472788) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329300533) (lf 738671712278970388) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1548437) (lf 1135001675037114412) (lf 1548437) (lf 1548437)) (node (lf 1614019) (lf 810743596881182766) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 138001058480184) (lf 1876163) (lf 1876163)) (node (lf 141303956299961) (lf 1107994369514717254) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11745452171) (lf 138549404860480) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 9298059832039456702516) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1130512370469748792) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 9076861016248450646038) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 134702322573477) (lf 94564442800168) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 16643784768) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 7231952413996934955016) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3441021) (lf 1153052358839484472) (lf 14161191059)) (node (lf 1548459) (lf 7896017206044386557996) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 9298239994716249522262) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 1071939184216621078) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400995) (lf 900818892459933748) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1135002771931004974) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1130517865612050452) (lf 7047258149) (lf 7047258149)) (node (lf 2089211) (lf 7305658332095684329492) (lf 2089211) (lf 2089211))) (node (node (lf 97318390243469) (lf 1135017070347386952) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 9298122882434240004148) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1130533261996294212) (lf 16040960235) (lf 16040960235)) (node (lf 3375377) (lf 1098975077108449316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 101166881636408) (lf 11208351879)) (node (lf 1499191) (lf 116553870213160) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 1117009269242888264) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363505) (lf 8560226073697495678984) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1745045) (lf 100066497314856) (lf 936857580050448454) (lf 1745045)) (node (lf 12685058221) (lf 136350985093164) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 138000521560072) (lf 6510321749) (lf 6510321749)) (node (lf 69826975162455) (lf 891803995214495782) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1026919682161262724) (lf 954863187500105782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 9298122879135705120814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845)) (node (lf 9445872513899808129212) (lf 9076861015148939018260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1360147564766552106) (lf 1144026466477916236) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 114912724082829) (lf 136351656181814) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630956) (lf 1130531063778312272) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260709) (lf 8560226089090658467876) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1071953479478394918) (lf 1335429)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262754050588742) (lf 1135043457754038326) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9298240007368016167084) (lf 1130538762238869612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 3309929) (lf 1098992670099800144) (lf 11476787339)) (node (lf 135802505322663) (lf 136353669611560) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 1080976068271931468) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 828759097855115276) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237141) (lf 139648916504616) (lf 9076870070726705397868) (lf 1237141)) (node (lf 139650796011694) (lf 1080958476085887020) (lf 139650796011694) (lf 139650796011694)) (node (lf 843877) (lf 1130517865075179532) (lf 843877) (lf 843877)) (node (lf 140204310192311) (lf 936849887092932664) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338833174537) (lf 117660831105088) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 954862082686713908) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 138001058758712) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969585) (lf 1044931880640380950) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 8781532975879558823974) (lf 1409392645)) (node (lf 1482805) (lf 1135039055815114819) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 963886874261880896) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090799) (lf 792724803009429512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9597698182) (lf 3162487) (lf 1153029269094957112) (lf 9597698182)) (node (lf 136901614297269) (lf 6715398563727063498796) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 1144030862041153620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936101522781798452) (lf 936830095883632660) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 120958896734348) (lf 107214061174830) (lf 120958896734348) (lf 120958896734348)) (node (lf 1613893) (lf 9371756733043346669614) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 138004279705704) (lf 1892547) (lf 1892547)) (node (lf 136905641238713) (lf 1071971070053826640) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1417261) (lf 139646432993344) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 918833286473154612) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1130533261190987832) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539279) (lf 9076734924254977064998) (lf 1105927)) (node (lf 101716973625493) (lf 900815587817930792) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1135039055815114816) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 1153022668803866632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243022085866012676) (lf 3359103) (lf 8560181070686570725444) (lf 1243022085866012676)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 136355548889184) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 96768030261284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 24741763391493) (lf 954862087988478004) (lf 24741763391493) (lf 24741763391493)) (node (lf 8412670172896167502018) (lf 7822338317239982850094) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 1130534358286712852) (lf 7852564549) (lf 7852564549)) (node (lf 68727329366077) (lf 828759098391986196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 130304007577741) (lf 963882476215304259) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 1144013269855109172) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 140750642700356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277077) (lf 9002839860469435924516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 1107986675215024184) (lf 13356032135)) (node (lf 65424767508503) (lf 138546787123240) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 9371909869724328706120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 1071931485487562760) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925125) (lf 112155286634531) (lf 140750776631366) (lf 12147925125)) (node (lf 16980091053) (lf 900814489917128748) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1130517864806744072) (lf 8389369941) (lf 8389369941)) (node (lf 13798732086116386390070) (lf 1062940781054885926) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30239724216359) (lf 107214598307894) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1135002771931267118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 140754333909014) (lf 7047274567) (lf 7047274567)) (node (lf 1720444884832141374) (lf 792724803948953622) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 131403519221931) (lf 963886881576763476) (lf 131403519221931) (lf 131403519221931)) (node (lf 121510062301381) (lf 900819987475267638) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873101) (lf 1130538760359821392) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211559) (lf 9076734923155465437220) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3391789) (lf 9076861023945032040484) (lf 286725)) (node (lf 131404458762415) (lf 136353669611587) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 1117004869988352054) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 138005084799064) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2751537157) (lf 3514795) (lf 140750643134532) (lf 2751537157)) (node (lf 93696104730989123407855638) (lf 1080973869248479272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 9298239987019668127816) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314353) (lf 9076861008551869251592) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5838659603) (lf 117653515862051) (lf 1098992666073038928) (lf 5838659603)) (node (lf 532543) (lf 1117004869317263404) (lf 532543) (lf 532543)) (node (lf 16980353229) (lf 1130534357481406472) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672231) (lf 107763951845444) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100617059360903) (lf 1144014369366499382) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1135043457217167406) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1130504672680280102) (lf 7986798663) (lf 7986798663)) (node (lf 141304358887647) (lf 8560036930209727168534) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3506491) (lf 7305739406784581795878) (lf 1597575)) (node (lf 16107577518) (lf 16644333664) (lf 16107577518) (lf 16107577518)) (node (lf 1712209) (lf 1080973869248479296) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 3020005381) (lf 3309933) (lf 135251742343256) (lf 3020005381)) (node (lf 9076653869361651925142) (lf 1144031961552699432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788998) (lf 9298239989218691383372) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16309182643) (lf 140749300662284) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416376969) (lf 94568939257900) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028280) (lf 9298239971626505338924) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 1130537656284774412) (lf 843843) (lf 843843)) (node (lf 9150697582724241866934) (lf 936856484162699332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 57727112224777) (lf 131948912074816) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 1135006070465888308) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 138004279984232) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304291885296) (lf 1153022669743390742) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8560181054193896308774) (lf 9463472261)) (node (lf 64324987297813) (lf 138555109695612) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1144030862041055296) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452463) (lf 882802293115224072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18253709320) (lf 3342711) (lf 1044936275599753272) (lf 18253709320)) (node (lf 499755) (lf 1116988376642601004) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 1144050659022061652) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320661) (lf 828744804338171926) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 19193643030) (lf 1135002774548742190) (lf 19193643030) (lf 19193643030)) (node (lf 97926090784102505085681668) (lf 9297978763947629002798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 17181925518) (lf 1990851) (lf 1990851)) (node (lf 1121531563521933496) (lf 140753864081524) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11068532857727317475340) (lf 954873085252239432) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 8855392017465150701620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080992019110461640) (lf 891820486613844036) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3383707) (lf 1153012775078117412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 1153049059096592422) (lf 4764917767)) (node (lf 134702322458773) (lf 1080962874132037672) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 7822338331533634011208) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419363565) (lf 1153029265873731592) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220755) (lf 3506559) (lf 1044942872669519940) (lf 1220755)) (node (lf 1548349) (lf 9297978762848117375020) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1144052852273938528) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 90169483657252) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88255274414891845003001860) (lf 1080971125033140276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 954858784957300782) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 138000521674774) (lf 15638241477) (lf 15638241477)) (node (lf 114852565098911132447113276) (lf 7305739396888977145876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8707655931444491223180) (lf 1080976071694614604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 9372080995515052818484) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 1130533262130511942) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408159) (lf 8560172045895129923620) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3506479) (lf 828759099599945766) (lf 548871)) (node (lf 105015105872015) (lf 1144030864524427348) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 9298113876334496874550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 1130533264412213352) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13490004101) (lf 3228003) (lf 1062958375522631750) (lf 13490004101)) (node (lf 105015777091751) (lf 954875276826345512) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 9298113888429124780108) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464107210014896) (lf 738668413609869324) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282159251) (lf 131948911853603) (lf 9076861048134287851600) (lf 12282159251)) (node (lf 8523341879) (lf 9298113870836938735660) (lf 8523341879) (lf 8523341879)) (node (lf 17047478486) (lf 137998239891468) (lf 17047478486) (lf 17047478486)) (node (lf 136905775440055) (lf 127555161145448) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1035927981531652258) (lf 109964249595968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 7379517383576880857140) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 137999850078246) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099734106334) (lf 9076545764274534137878) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9002839861568947552294) (lf 1597587)) (node (lf 12282405043) (lf 138551552344160) (lf 12282405043) (lf 12282405043)) (node (lf 7583965257) (lf 954875276826345536) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 1153003977105915912) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472331) (lf 3408241) (lf 1108015262517346412) (lf 13758472331)) (node (lf 1515577) (lf 139646433230888) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 9372081008709192351820) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415221) (lf 9076861010750892507148) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1515657) (lf 94564442988588) (lf 1515657) (lf 1515657)) (node (lf 581699) (lf 810743594733699118) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 90169483943972) (lf 1892581) (lf 1892581)) (node (lf 136905775554793) (lf 1044943974731415622) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745468587) (lf 16643547200) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 900818887963639860) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 138005219508342) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3187075) (lf 936831191771381782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 9076689888258703278118) (lf 10000375941)) (node (lf 101716973740197) (lf 900814488306286632) (lf 101716973740197) (lf 101716973740197)) (node (lf 16107839688) (lf 1135024762163740736) (lf 16107839688) (lf 16107839688)) (node (lf 1144046262788374702) (lf 1062946278210371592) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 149538950184968) (lf 3375485) (lf 1153049060304551992) (lf 149538950184968)) (node (lf 11585104751533025017898) (lf 7379508371979579588652) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1549287205854937160) (lf 1135024762163822678) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104933028069) (lf 82472902262806) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 417827) (lf 819754099167117364) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 95663954591790) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 1130504671472320532) (lf 7315726437) (lf 7315726437)) (node (lf 1024123) (lf 7674584206371291693076) (lf 1024123) (lf 1024123))) (node (node (lf 97318390292621) (lf 1080973869248479299) (lf 97318390292621) (lf 97318390292621)) (node (lf 876619) (lf 963869282746941492) (lf 876619) (lf 876619)) (node (lf 1925227) (lf 107760394633284) (lf 1925227) (lf 1925227)) (node (lf 3293449) (lf 96768029818916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3342681) (lf 882806693846089784) (lf 11208302727)) (node (lf 9002839869819446395028) (lf 1080963973643681832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076821) (lf 7896161336625625464904) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192074449) (lf 8707754990291166740488) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408787) (lf 95668450738216) (lf 9076861041537218084932) (lf 14295408787)) (node (lf 4094074925) (lf 963864884029161516) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130484879457419272) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 140748495372324) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 810742502000967812) (lf 100066497396790) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 9371900848231422787630) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1130517865746268182) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131228) (lf 1153035863748902932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1433647) (lf 1135019267223158860) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 963870381587300406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429613) (lf 140754334302278) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522847) (lf 8560181053094384680996) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 96768164036646) (lf 1106053)) (node (lf 8781442908838841073806) (lf 1080981571400237142) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 1135007169977778230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 140754334580840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 3211625) (lf 140750777352262) (lf 9597722763)) (node (lf 100617327796375) (lf 1144026463994478632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1117010369022967884) (lf 1761367) (lf 1761367)) (node (lf 9445818463007429755056) (lf 7674584201973245181964) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429905047) (lf 16643547176) (lf 140753461166168) (lf 14429905047)) (node (lf 12819292335) (lf 1117010366875484204) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802136) (lf 1130504670935449612) (lf 193520556802136) (lf 193520556802136)) (node (lf 135805995245751) (lf 17181311118) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31338833174565) (lf 116559171977280) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 9297978767246163886132) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047)) (node (lf 9408965512754617893054) (lf 891809493309505558) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 882796792335859750) (lf 1409359877)) (node (lf 16308953267) (lf 139651063988320) (lf 16308953267) (lf 16308953267)) (node (lf 925777) (lf 136353132675136) (lf 925777) (lf 925777)) (node (lf 8523735087) (lf 7674584199774221926408) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758734477) (lf 3195253) (lf 882806687940509752) (lf 13758734477)) (node (lf 35737953542185) (lf 139654620758056) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 1080980466318442580) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 747678911533727764) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1548429) (lf 1135001672419401772) (lf 1548429) (lf 1548429)) (node (lf 1630403) (lf 8855247898978539700270) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 138001863786564) (lf 1876131) (lf 1876131)) (node (lf 136905775456441) (lf 140750777073734) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15772016811) (lf 138546787147840) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 9371846808334429126708) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1130517868027969592) (lf 132506789404873) (lf 132506789404873)) (node (lf 3285391) (lf 792724804888477732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 8707800042780114944038) (lf 13221666949)) (node (lf 134702322573461) (lf 136350984929320) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718215763) (lf 138546787385408) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946281) (lf 7305739390291907379208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 3473789) (lf 1153055657374416952) (lf 14161436819)) (node (lf 2056381) (lf 810742497369554988) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 9372026971011221946454) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 1098960781980893206) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1466531) (lf 900827139937992756) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1144009971319963694) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 137998642118676) (lf 7852630117) (lf 7852630117)) (node (lf 2056435) (lf 7674593213570546450452) (lf 2056435) (lf 2056435))) (node (node (lf 130304007577765) (lf 954875282128011340) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 1080962874132398132) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1130534361507938372) (lf 15906726091) (lf 15906726091)) (node (lf 3408145) (lf 140749300858916) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 1044936280431722552) (lf 13355835527)) (node (lf 34638441930775) (lf 6442975272) (lf 34638441930775) (lf 34638441930775)) (node (lf 64327672045637) (lf 9298113886230101524552) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507191877809) (lf 1153035862943596552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925125) (lf 10939269160) (lf 1153035867104346182) (lf 12147925125)) (node (lf 1548469) (lf 1135001672419377196) (lf 1548469) (lf 1548469)) (node (lf 6510321741) (lf 1130504670667014152) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 936839991488282662) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8412526040113556504708) (lf 954863182198366262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 9371909855430677545006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 9335178535360133824700) (lf 6125057705276382412822) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1360147564766552102) (lf 1144026463994478659) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 130305886871749) (lf 1135007169977516086) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 1130533262801600592) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309861) (lf 8707800041680603316260) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1098975077242667046) (lf 1597573)) (node (lf 132503030849709) (lf 1144031966183538774) (lf 132503030849709) (lf 132503030849709)) (node (lf 183623811153990) (lf 918844280247222336) (lf 183623811153990) (lf 183623811153990)) (node (lf 8855504637150434525356) (lf 140754334613612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 3342697) (lf 140751448440912) (lf 13624270987)) (node (lf 135802505322647) (lf 1135023662652096552) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 136353132838988) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 882802293383659532) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659209) (lf 139651063988264) (lf 9076897092324469669996) (lf 10134659209)) (node (lf 1441187619047702584) (lf 136350985355308) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 137998105247756) (lf 942181) (lf 942181)) (node (lf 135805189939383) (lf 101164599935032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999399) (lf 10939531328) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 963869282075672628) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 138001864065092) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751857) (lf 1062946279149895702) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 9076680881059448520742) (lf 2483134469)) (node (lf 64324987412517) (lf 1135039060579942512) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 116554675683392) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 6789149491433807593480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95667109314694) (lf 3211639) (lf 8560181064089500958776) (lf 95667109314694)) (node (lf 16711622839) (lf 783720897457799212) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 1117024663211212884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724936101522781667380) (lf 140747421630484) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 19193643030) (lf 918829992434565166) (lf 19193643030) (lf 19193643030)) (node (lf 46734412161093) (lf 819750793988456494) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 138004548141164) (lf 1892515) (lf 1892515)) (node (lf 141303956185273) (lf 1098992667818098768) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 24741897609229) (lf 139651063988288) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747652) (lf 8855355988668131672116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899593) (lf 1130534360702631992) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 7674593222366639472676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1153035864956862502) (lf 1543577607)) (node (lf 134702591025317) (lf 1135002771930857512) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1144046255204073536) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 7305793433487435923464) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1243039678052057092) (lf 3383707) (lf 1153030369411907652) (lf 1243039678052057092)) (node (lf 1466539) (lf 819749694476828716) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1135039055815114848) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 828752500919566372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139809902597) (lf 954870335466537012) (lf 29139809902597) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 8855355985369596788782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1130537656821645332) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347548) (lf 891809493175287828) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 103915460010125) (lf 963882483530252364) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1117024661063729204) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 140754334285892) (lf 1941613) (lf 1941613)) (node (lf 3162391) (lf 1153022670682914852) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 140749837828152) (lf 7305658333200028598407)) (node (lf 65424633258007) (lf 918844280247222312) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 1080973869248675912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1098953083654438920) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295408773) (lf 112161125400616) (lf 9076861042636729712710) (lf 14295408773)) (node (lf 2072765) (lf 9298059827641410191404) (lf 2072765) (lf 2072765)) (node (lf 8389369933) (lf 74775045799944) (lf 8389369933) (lf 8389369933)) (node (lf 13798700558169410289718) (lf 1071947980309643302) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 56628540153895) (lf 1080963973643788342) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1144009971320225838) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 138000521789476) (lf 7047274535) (lf 7047274535)) (node (lf 1720444884832075838) (lf 7231871356900223533078) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 105015240155303) (lf 116554675683395) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 1117002670965063734) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 140754334384208) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260711) (lf 1153035864822644772) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 1153051257985663012) (lf 90119)) (node (lf 131403519221903) (lf 136353670520916) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 9298077847537477845046) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 138005219033176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 4899282953) (lf 3539297) (lf 936857585956028486) (lf 4899282953)) (node (lf 93696104730988573316399126) (lf 136352864206888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 7896161338824648720460) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 1153051256106614792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838659591) (lf 117660831105064) (lf 1107999865461997648) (lf 5838659591)) (node (lf 8523358271) (lf 9298077842039919706156) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 1130537656016338952) (lf 1810637) (lf 1810637)) (node (lf 140204444672215) (lf 108863463473222) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005875364007) (lf 1144021519950659638) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 1144050656471924782) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631)) (node (lf 141304358887615) (lf 8707610882799672016918) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7674674288259443916838) (lf 1204363)) (node (lf 16107577516) (lf 16643784771) (lf 16107577516) (lf 16107577516)) (node (lf 6510223437) (lf 136352864206912) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574823) (lf 792710509358055432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5167751181) (lf 3162479) (lf 17181311064) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 131948912312360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 9372026965513663807564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056519836713138) (lf 9002839847275296391180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220745) (lf 107213926957100) (lf 1220745) (lf 1220745)) (node (lf 175926223011896) (lf 9372026947921477763116) (lf 175926223011896) (lf 175926223011896)) (node (lf 942187) (lf 1130538755796418572) (lf 942187) (lf 942187)) (node (lf 9372063017957162926262) (lf 140750642856004) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 57728185999369) (lf 131954482479168) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 1144013269854847028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040712) (lf 138004548419692) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 141304291852528) (lf 1153029266813255702) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 8707755006783841157158) (lf 10000343173)) (node (lf 93089501971846011145191444) (lf 139654620758083) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027423944) (lf 117654187327552) (lf 14027423944) (lf 14027423944)) (node (lf 1144046262788374758) (lf 936845488643768328) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 149538950184968) (lf 3449251) (lf 1098979471933505592) (lf 149538950184968)) (node (lf 516139) (lf 9297942734051098345516) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 9372081013107238862932) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641320629) (lf 882787999866716182) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 1135002771931029550) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 918829986595995694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1130485979774369812) (lf 1990819) (lf 1990819)) (node (lf 1153058410315186360) (lf 6124994653782087483412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11068532865973856059404) (lf 963880277192015907) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 1117009267900710964) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 1130512371275055172) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178761) (lf 828759099465728036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 9076861025044543668262) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 100059853537320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 7896125307828606435400) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107217) (lf 7674737322161552801800) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12147925139) (lf 13086752803) (lf 1062957271447437380) (lf 12147925139)) (node (lf 4362575925) (lf 900814488306450476) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 9372081028500401651824) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 1044925283033743396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414894044026257412) (lf 136351522775092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 8855392014166615818286) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 1130504671606538262) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719085) (lf 7674674278363839266836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8707709976289488486540) (lf 1080976068271767619) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59929625468997) (lf 900819985864589366) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930605) (lf 1130534361642156102) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440927) (lf 1153029267752779812) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 882802295128490022) (lf 286739)) (node (lf 131403384938639) (lf 1144030866671910996) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 8855401025763917086774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 1130534363923857512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 109960357789828) (lf 3260771) (lf 1071965574777389126) (lf 109960357789828)) (node (lf 101717107859607) (lf 1080976068271767592) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 9371900864724097204300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8892402629997261095088) (lf 96766553849868) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 131948912074792) (lf 1153055658985029712) (lf 14429642899)) (node (lf 516143) (lf 9371900847131911159852) (lf 516143) (lf 516143)) (node (lf 53332555800657) (lf 1130484879725854732) (lf 53332555800657) (lf 53332555800657)) (node (lf 136905775308983) (lf 129754184401004) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1035923583015338118) (lf 112161125400640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 7527091336166825705524) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1130531060959739942) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099734106302) (lf 1153012774138593302) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 1153022670817132582) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 139646433230883) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 963882476215304256) (lf 663625) (lf 663625)) (node (lf 7584210991) (lf 6125057697579801018376) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 3457393) (lf 140753327489132) (lf 112711552835723)) (node (lf 35737953558581) (lf 136355548889128) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1117010369559838804) (lf 135804653068487) (lf 135804653068487)) (node (lf 64329148440629) (lf 1153051256375050252) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 101165137297544) (lf 107213927219244) (lf 101165137297544) (lf 101165137297544)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 137999850520614) (lf 1925349) (lf 1925349)) (node (lf 136905775554745) (lf 1062958373240930374) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11611234443) (lf 16644595776) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 8855337974269622157364) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960348811304) (lf 17181925552) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195139) (lf 1153035863883120662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1153030367398641702) (lf 11074117765)) (node (lf 134702591025331) (lf 918828887084204072) (lf 134702591025331) (lf 134702591025331)) (node (lf 131955422757064) (lf 1144031961552699456) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788341934) (lf 1098975075229401096) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1543675923) (lf 3391869) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 1549291054346977352) (lf 1144031961552781398) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104933028053) (lf 1044917586452348950) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351843) (lf 98966985769012) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1080959575597252654) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1130511268542185492) (lf 7852597349) (lf 7852597349)) (node (lf 1040507) (lf 792724803814735892) (lf 1040507) (lf 1040507))) (node (node (lf 95119232770189) (lf 136352864206915) (lf 95119232770189) (lf 95119232770189)) (node (lf 614411) (lf 8855401024664405458996) (lf 614411) (lf 614411)) (node (lf 7449976939) (lf 138001863344196) (lf 7449976939) (lf 7449976939)) (node (lf 3326217) (lf 1044931881579905060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 891813893100847160) (lf 13355786375)) (node (lf 9002857884217955877012) (lf 136351656099880) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 954873078608461896) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074417) (lf 1153030365385375752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220741) (lf 98966985670696) (lf 1153051260133146692) (lf 1220741)) (node (lf 8389107765) (lf 94564442964012) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977738) (lf 1130485978969063432) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975260727) (lf 96768164479014) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026919682631049378) (lf 107214598045750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 8855401021365870575662) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 137998776336406) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345131196) (lf 1062930883168370708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1360121175480811558) (lf 1135019264605519939) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 100344827939109294114947084) (lf 100062001102902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 114357464399952) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178789) (lf 1153030367264423972) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1044931881714122790) (lf 1138821)) (node (lf 8781505959783715651726) (lf 136353803845699) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747527) (lf 1144014369366736950) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 3228009) (lf 114361021169744) (lf 11476770955)) (node (lf 135801968418983) (lf 963886874261880872) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 9298122895628379537484) (lf 48934106587207) (lf 48934106587207)) (node (lf 1990771) (lf 792724803277864972) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 16644595752) (lf 140753863868504) (lf 118209782145171)) (node (lf 17114325175) (lf 9298122878036193493036) (lf 17114325175) (lf 17114325175)) (node (lf 193520556802128) (lf 1130511268005314572) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204310323415) (lf 882806691564388408) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 22542605918217) (lf 116553870237760) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 900818886352961588) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002361) (lf 936845489583292438) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 8560172046994641551398) (lf 2483101701)) (node (lf 16308920467) (lf 136355548889155) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1135019264605519936) (lf 5436448841) (lf 5436448841)) (node (lf 110621361578709332567834670) (lf 8560027915313891016712) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828891447050372) (lf 3277173) (lf 8560172056890246201400) (lf 918828891447050372)) (node (lf 1405154423445291048) (lf 1144052852273938472) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1108007568553951430) (lf 136353669709908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 64328208916533) (lf 96766956519444) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1810573) (lf 810743601377476654) (lf 1810573) (lf 1810573)) (node (lf 1663171) (lf 1116991675311751214) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 138001998004294) (lf 1925351) (lf 1925351)) (node (lf 141303956283625) (lf 114358739468368) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15771984011) (lf 138551552344128) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 7822338320538517733428) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 138001058037816) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293443) (lf 6789149506826970382372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 8781587019075087368230) (lf 13221798021)) (node (lf 103916265447589) (lf 1135001672419213352) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 139646433230912) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 8560117987306438590472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 945853788350218387) (lf 3506557) (lf 7674737355146901635140) (lf 945853788350218387)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 1135043459901522006) (lf 680011) (lf 680011)) (node (lf 136905641074869) (lf 1107967981235650582) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7896107279136445759534) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1130531059751780372) (lf 7315693637) (lf 7315693637)) (node (lf 2056427) (lf 8560036929110215540756) (lf 2056427) (lf 2056427))) (node (node (lf 103915728511117) (lf 954875276826345539) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 136351522226228) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130537660042870852) (lf 16040943819) (lf 16040943819)) (node (lf 3457297) (lf 7674674287159932289060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 1062950678941237304) (lf 11208417415)) (node (lf 31339772698647) (lf 131948912050216) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 9371900862525073948744) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 1044909887320686600) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408773) (lf 13086752808) (lf 1044943972181147718) (lf 14295408773)) (node (lf 16980091061) (lf 1144008871808335916) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 1130511267736879112) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 91268995285030) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1026919682631049348) (lf 954870335600754742) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035937878814244998) (lf 1080959575597514798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 1130537656955863062) (lf 7449944167) (lf 7449944167)) (node (lf 2089087) (lf 792723704437309462) (lf 2089087) (lf 2089087))) (node (node (lf 97318524510375) (lf 1144026468625399884) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 1144014369366474806) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 1130534362313244752) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3326245) (lf 8781587017975575740452) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 1107982276497424422) (lf 1138823)) (node (lf 11879694508) (lf 131952334995552) (lf 11879694508) (lf 11879694508)) (node (lf 183625824469066) (lf 954873077803057216) (lf 183625824469066) (lf 183625824469066)) (node (lf 9298240007368015970476) (lf 1130537662861443182) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 909820592747806859) (lf 3195245) (lf 127555160834136) (lf 909820592747806859)) (node (lf 135801968320663) (lf 1144030862041055272) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 1135019264605683788) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 96766419206156) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376981) (lf 810742501865848876) (lf 1153055660864077932) (lf 12416376981)) (node (lf 1441187619047702584) (lf 1135001672419639340) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 1130531059214909452) (lf 827459) (lf 827459)) (node (lf 9372063017957968363734) (lf 1098979473678565432) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57727112241161) (lf 6442999872) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 98962489475124) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 138001998282822) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410608) (lf 1071953478404653078) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 1153029267886997542) (lf 4630618117)) (node (lf 31339638464533) (lf 1144046255204073539) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 1080980466318344256) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 8560036922513145774088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11678113930) (lf 3252619) (lf 9002902921859335503928) (lf 11678113930)) (node (lf 16711622837) (lf 7822203208151649861676) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 9298239993616737894484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724904574675183108148) (lf 738672811790598166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2342934) (lf 95668451147822) (lf 2342934) (lf 2342934)) (node (lf 55531042086981) (lf 7822239238048180518958) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 138004682358894) (lf 1990891) (lf 1990891)) (node (lf 1153058410315284712) (lf 140751448162384) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 59926403915789) (lf 918844280247222339) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 1117004869854134324) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803273) (lf 1130537659237564472) (lf 136905372803273) (lf 136905372803273)) (node (lf 3449251) (lf 747687704002871332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 1044926379995103270) (lf 2617319431)) (node (lf 134702591025301) (lf 900818886352863272) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 138555109113920) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 7674728314962298044424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1243039680132456466) (lf 3408255) (lf 936856480538820676) (lf 1243039680132456466)) (node (lf 2056371) (lf 7379517379178834346028) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1144046255204073568) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513108) (lf 882795696448110628) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88253503491431971867082756) (lf 98966986031156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 1117004869451481134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1130538756333289492) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050675347516) (lf 936845489449074708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 130303739076749) (lf 112156629106755) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9298239976024551850036) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 1130517868967493702) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277079) (lf 7305793448880598712356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3408225) (lf 891820490170613828) (lf 1122313)) (node (lf 65424633159703) (lf 954873077803057192) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 136352864403528) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347121) (lf 1107960283043397640) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295670933) (lf 112163272884264) (lf 1153051260267364422) (lf 14295670933)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 137997836812296) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672243) (lf 1107976777328672806) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88859811084653856798556166) (lf 136351656206390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1117024660661076014) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 1130517866685792292) (lf 7986864231) (lf 7986864231)) (node (lf 14093884496544902529086) (lf 7305658333195195957270) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 97318524477583) (lf 116561319559252) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9371846809433940754486) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 138004279394392) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309863) (lf 1044925280483475492) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p36985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164479881331e59477602d91a5066a0204041805f00b6003400091d7017e3bdc75a8ef908e2154409983491dfa20e42ca87b106f6219c8edc49509994766040808300ba017c099919f0f7611bc1f48f751f163e1c0a780530ada07541328174a3af0ebc3fbc58f0fa11eee2bb8551001600048cf85ad014e22740b187bb0fed474e040808300c2016c0a8820103fe3cc475c8f2b08e204cc8a98f2ca3a3075411351cf9dfa46ee2388132a33307f40fb82e29ebf46641a44133801a00042a885772375001e139800701860204041805d00be018409980a902363d7c8e78f2903fe41028e7c05b001a00043e885750b3a163c7aa905120a611c48e1c551237716b48bb83489ebf0cec061808300be01fc02d800900020f1c1df858f066a0dec24a91c31eaa41442388a55899a219c46587d901b904ce02f806100b6421c8ea9012800f001c13980810106017402f806100b604cc52a91bb1ebe11243e886810b3a3e1c1f48a7c9ebf112c3448f5ea3773b240ff8f7e9ebf0cec02e805f00fe016c8e18f8e94ab04cc0038123067609cc040805f00fe016c223844b0d12087434391c307863c0413980bb004e046425a87471522029c52a4133800e111c02d800704e60204041805d00be01847af8f951ef63b0c1d78151041a02ec10782091f323e6c0138f9f0aee04ca8c4c8991ec322a443441338aa2359400680010896194c2d588950f6220e41a4847108de3d247d0813301e20b8c34f8238813b027405d4f5f823609cc041805f00c2016c7b08eef20223d3c80a80bb075e11c40139017023212547af4f61867609cc03f805b23853d7e2a88f13801a00048c0834890c713bc16a813a8fc7218c3f147b3866a0dd2054cecb03fe3e02003c0c30142001c0dd833b04e60204041805f00c2016c28380a90f66475a45fc15103211ece283833b0102020c02e806123a21134340841314e20f248e491288153141c1ec805d00be018402d8f5f0f6611340bb811b02760b3c16988bf0fa218fc05448bf801a00240008f5d231242223e8c33506ed1ece1ec805d00be01843d98f951ef63b0c1d7820f1f36467c7cf47b38a0e0cec02f806100fe016c08d813b059e0b4c16a91c32022084c2ca850707b2016c19a83af06f612c425a84ab09de0f4c05d8f1282ef3e5419a91ba81531674109400787b20cec18582730186020404180a100ba017c030807f00b6003400380010a0e02a445f87d10f6620ec1a3854b0aa2157c0bb82f90276046c7b0821d239e10540ea8f78a39f11348e18f7f075e3e128e1c151239d3d8602e805f00c2016c7af8f951ef63d848dcc335237105de28383d900be018402d91d302ed3d8602e91c31ec20ebc08d8f9aa3a7141c19d91d323af10341e980bb1e523bd48eac151231d474e52691d1888a089a0bbc05d1ebe474409d811b01de03c40bb8f76a3a301740998f6115f613cc8e84f61a3860ebc7b08471213d47468e28afaa39f06442c8859d078547360138118a36346c43f151cb8276138417151c9883a471e3e087e8a38b04f43e2c7c50fc5470e19d805f00c201fc02d901102a20f0c8a9c59103211d763a6875c9ebf003400480011f2e046c7af9189212d21668a988589e273c348df8f12a383174c32351bf8af245e28dec1ff1d8d46ee7ca8f7b237316741bb51b78b3606428dac151032546ce28180f30275215642a91b191ba21f207bc0e901ee00ba8d7c1ad042d22fe0068007000202a445f8344a35b13fc24551ab866a0dea8d4d18b0a2d469e19a859d06f546960a8859d0325468e41c88cb103546863cc8c54917f20ec45f87d0a33f15dc8bc517b8aa245ea8cec50301e6124a8cdc8dd10a94666070883d0fb722a43ed48a1917e22828cbc69b0dbd46568bf84caa2fb45f43ec51938ea21dca8c8c8cb1071463e2ce8190a31b228445f883a90c3237443047c18f822162402c8d110091f163e2887d0a2d462e8a5887e90c7237446647bf8f7e218a8c4c471068a20f43da87db01b9461e41f887b0fe946162828412a30717743305181899a45fe41c917d9196219a897c52b225e20da8bdc5570cc11e3e3a9878ea2f300340008551068e16b48bbc83911962252455c8ab0cb945d62c986468b9706b410945c98b9214b42e551738a7214fc32348db8a5a14bc32348ab91b6237445548af8f8222ba8b8c2dd043545be0a9815505c545b60d681e6a25b1d3c315912ca2d71d4417d86170ee94576180915ca2d31f043eb80c8915b22b418f516785d60ba457e481191a220428b2c337067213ba8b1c24d119d458603c8376a26f08b4467c1ad05e60b8a456d14b10551ef63a682f10bce197445588ad0f8a1ef442a88cf226e1d8a8afc22503cd45761158284a2b715bc1b051598fde455e46487f88c9f0284064464d8c9a14dc32740bf817e007c060483390520c7a3e1c7c31065203e3e1880ea2ab1eb4444852aa2a345443be51539162238a8a8c8e3101722c4405514f88ae12328a6c65d0ec622b48a5c8d1119d44fe3a7913ea2930c148a3c323228b050c8a1c829228323743f1513f8c560c4c3be913d828644ee47287eb910a1faa89cc8dd11b544de269841ea26b0bcc0f151338a5644c6449912f91922222896c3070efa0c8c895c8db11ba20a2193c4310a2d0c9619382c3064944a61828140a24f10c4892c4271945) (ReplayFast.packedGroup 6 0x15947aac46306c13bee844812320de046c7ae8d9f00b608240a880bf0176083c1068017004e423c08c829505c63bec84582f505f205b47e4881d047e41fc77ec3b514bd3bee6cf91bb212641fc7e485731def05c489b81729113016c4448eb583fe0302104c09b041202e2444c4950266001c040808300c2046c09181151eba422452a907f017e0834107815100b602ec00b915300c2423c8378f5d1b3e054402d908b21263f242b98a6f032205c40b9859b119e094c3a248638dfa14742d644ab804e02ea006c00d0002470a099c88901860204041805f0266218c77a812302363d542558eb49de308d41714eb5a04e0cd402d80bf06f602ec10182070a5a14f42cc858f002e009c82b90530232424c1518fbd045a05ca255d0510246409c08d8f55092a295481984ab096212546c5833500b602fc05d809d03f2081c00b802909de415c77d8efd20aa176c81c83352126002c7de86970ae615241b6836090c7222402f88631dee046c75a8f571de13be636b87449de3017c69783350102020c02d91d720b20dec77c8ef10b2a473a7abc88900be218c77b811b1d6a34bc041805b092a295482c8ef090c7016c05d8029004e005c09980bf040e080c8eb81230236222419a80070102020c02f886306f60dd408c852d0b320ea4151822d02e63d5c811902920561eec7db4f579eb2406c81b905f1eae20747e04f59a07641847ac881d1f85406e81e901b206a1eec7df503d9ea21eec7a5501ba12646ec7dc486380b6475c09184b5022a29bc3a38689202a016c05d8027013a046c0508119096212ac43150158a0e112a099c11b11120cd406180810106017c02d90131e9e40548f8847123ae405c0998a55203612548ef4f8185d60c8a131c56f00ae074413181749e6707440b848698fe2206a005c577001a002c2e786550a9a14ac89885ae8f6b1ed443484cc801300240009189056d222602d91d50b3a0cd408a837a903b157c006800108e208fc1a491a3056d1e563a98794880307fc05f43fb91522072003c2730186017402f806100b6001c1fd84011d923e542598f7e880309cc02e805f00b610047cb8f8101524692200c27300ba017c02d84011efa3dec76083a90fa216542cc8f891f1a11247c380c100be017402d91d71f0a020404181ed1111100602e805b0b3a46948f491bd1f250fee13980c300be018402d840107f63ca48439041096707fc8f043fb8802017c0308f331de602fc02f806108023ccc80880072062017c0308ef3040e41240f682730102020c02d80bb004e04641fd84b3209a12b48238889208a1a1c1da844c895b0ff4340844a87f709cc02d805f00c23bcc05d80270232048c00b809d040e412410181ed066636240408083207a41141fd84ad08ae413444491ef208d0fee81e8333096e13bc1fd844b0d121e4c28183630a5a14c42b787490e4140f619983b50aca40f41b091f388ae13ba82dc25304c60b8a799c27300b605440c58401000e018482d8f231e0e07b403082011e663cc28f5c0810106018402b80551dc2424c75c4f3382a209cc040808300c2016c08d81231d723c640c8852d0a6e166c2c88f331e5a222479783fd0d0218740ea8ee1212708fc849505b83fe083c0f6905aa313038445c881aa127002c00085770aa647aa82dc0610802001c83f908f02a209cc040808300b602ec04e8017004e04648a9849500c242241998d9f04e6016c845857723e6416c2599093111242342b583fd08960d8c32984630b5e4624266505ba0b613ba8f9c333095a115c8498889211a47be2b583fd06c5416e0a884dd236e12da200c00704e6030c02f805b0802469482d80bf1de9416e13991a5017e3bc4697905987520cd43e883750a5a14dc25884ab207a13bc1f883d7002e0d7a81ec3fb088d10068f781ed000e030c040808300be046c09184012066404c77a8f55204e414410390571b160cd4139805b0176027400b80270232125425884b50956416c2778efb1dfa41544449039a0a63bfe1d587f69dfb15ac20283629df7118c241917d04864162200c1ed0102020c02f805b23e2100477883a90102020c02f805b23ae1f4477c85950b323bf477f88891df611261fe8681089110060f6833504e6016c10380bb013a475c00b8027023212c425a84ab08020ea43e8852d06be0ff41fd84ef1b26363c6cb88891b21100681d8d87206e40f4277888920721a04200844aa3e30cd48078eef1b060ea405d809d0fa20dd400b852d096212ac1af836109fe13ba8f7c27323ab016c8ea517d801200048be48b991961f623dcc7b9117147b669f84eea3d716b40b287f1112947a61d487d0a3cf15cc02b835e911315fc006800b0a9a19542e785ad11261eb444488a70a561bbc31b51e590f620fa8f1c05f00ba016c0618f8123ae3e1419a8081010611c452a8133092a3e248efc59506f547763438224800f001c13980c300ba017c030805b23ba477c7d491a51f01477e061805f00c2016c08d91df23c241028efc0c30106017c02d91a51dea41447aa80b9004e046424a8a54a3bb001c139805d00be018402d91dd23be3dfc8f0c1510315477e139800723ba017402f805b234a02fc76051dd8236477405f91de94ab11c4004800114a945f6070917d09991fc646587f0a3bf0204041805f00c2016c7798f2b1d7205440c984710b2e)) (q (ReplayFast.packedGroup 6 0x412e3a783130ef6412689d8140a08f01ec8c7504581e6140c24650438a561be444588cb11792b6e17582e705d22b6a820c4e109b60c5c3c8503d8e120032444c5790a9e1a642d38893119222ec37d46e9829e013c0b646e3860a2222311c6e90a621b8a30fc6230a5e187a81dc74d09fa029c75885ef038e40e646a88079162201a81bc57b0b5940d63958ffca06715cc0ba4481890213ba3dec4350f7940ae34d86e0a04f1a6c2b786e081d70ccc2b9817501d603fc01780ad06c5409618a82a09e7710d479d50238ad610243114f3b8c5e3cea80dc1f30e9e45427e1c57b0afa41020b1c147007a06fc0b14fbb81fe09aa7d5c09501713ea604a80b69f431d4c3a887a29f3f45bc17186a304711c9e34d86e48e471c8c29c87269f3b02f40d7809503d1238614288e1102f231c40b4f9b88b21a9a7cbc845116b232c45a4f95812a02ea7c9c153035e00ba7c7c27903013e3601185489f17081c1124f89812202f27c3c32d00ce0daa7c2c7f3116f22a445b4f83845a0b8a7bfc1510b2e15227bed1570f8d3dde46587c89ebb455c4494f59908623243e344ab804212aa42fc8c710bd3d5e02583609ea715243aa86a109dd3d2602a83609e8f162c2e14f3388663322798c147230e059a797c4f70eb93cb619583469e5723244214f2984f229a2791c14702c51d7e3a6875e9e331d34177875e9dfb1d5477e4f07865615441ca83469dfb1a742774ef78aa20e642d64ef3856e3b5e3fc88c910313b560d6809b01713b4e36e87709da30f2c27a83ec9d9b10ec064488991121452765c4ff069a1032764c7530a161c6c3c84ec78f1e0a4410c4ec3861e050a760c3031f013ae636c86c90a913ac617885ef0ec5295617584f7114f145c444c323103b220c44288308f7f13cc26385108f771d4428086cf0ee91ec627e85e522991eb63df87e68ee714143b946378ea21dc43b9869b0ad21522256c14f009215c412e81728893004c3d887ae815301e405442998a2e1df4099d13910f902a619a84b50b320dea041c3190f29002e2b385c4801305441478190800f002402e800700c2017c7bf8f951d9207fc0618fa900163eaa006c3170f1d002e3448224800f0024061805d00be016c0038f971d9602a4060400780120204041805d00be016c0998f7b1d82475c7c280071f121654103867509061f4432583a90ba63df47c383e9237e3e343c08f8e800f017c099800900ba016c76080c100be04cc004805d00b63b048eb8f850aee3dec040808303da080c003800d05323df41d484490fa23e1c2cc85cf0caa15340058f8d0b621a644498f8b0f5a229c31b87771f1e1a2423fc7390f4d0a6602e805f1ef60204041919f0f760fa47ba8f870d024742006c05f00ba016c8eb8f851ef60aa42cc87d107523e0c7be91d923c63d1a003c05f0266002402e805b23ae3e142bb80070102020c7c1829914d204a41d48f47001a3df214cc05f001204cc02e805b23ae3e147bd80070102020c03f8f8314d204bc1d491d91ef904ce099859d066a0024040808300ba016c14c847f234a3bec2568ed31d9e19d4241837b0fa2192c38d83a90ba63b5c7638ed107d246fa256c299001204cc02d805d08fe0302241c6750c9911fe0ff82011da50a66099800900ba3e7c004805d1d86016c0fec20f018104ce02d81510b3a04cc0c741778d0e0ebc2e44133826607fc0048081010601748ea81771d9a0a4409482bd1dae3ac4543857f075e0ea47678ec7001b11c40064177826607fc004859d02a20204041805d00fe016c8eb87d11d9e0ea42bb8ecd025e3b1c00687bb08de3afc76a80530ae209940b941338b3a0cd4004805d00be018402d817723ae0dec1d48f9b092a3e647c9800900ba0204041857702a245e400687bb14aa0fa42378f771e923e747d0805304ca15a40b940098186017c030805b0266002479490871d6a4102004c13300be01840fe90111de600248248295840e02fa004c13300be01840fe8ef300b60024060426388fe120c27740098266017c03081fd0012048c812400980be018409981fd20220a5400380810106017c0308ef300b602ec0148017062a018402f8d8902363d4c8218009208a098c7dd85671ded098e015801700be018440e823f1eae40c2004c029002e017c03091bb212640c47dd857302e6017c0308ef303f20c546c4823b045a0024171847304c6412a14ac13300be01840fe8123204a0a5402d806100be04cc0fe80c11de50a56099805f00c207f47799011000e0204041805b0176005c0138029023604647a99043092a29548188a69076a41148498fbb0ae605c410e81d514da195482341fd8266018402d815111123c1c0fe8f310402165c0c741fd826601844448f0702a2016c0fe8efb1e5a063c0c5852d051e0a6414a8f1900c234dc040808302363ae479591bb1e5e424c79182e31dc247ac0e5817083fb018409988891a6e3c1c0a8800703fa12b414782951e3246640308d370102020c08d8eb91e563cbc7968687044e44dc0e88ee1103a08fc77e8f229e5f020404180612376424c7918ee123d615cc79944ad826601844448f07000e0544040808300c2016c08d812323a63c8c5348a6f03220ed42cd8f2d0e8e1a242568a6d0caa3cba444c05b1d6a222277dc1510b22063a444c06102662224003808101063bea7abc009076a) (q (ReplayFast.packedGroup 6 0x21b43e488cb107248543968ff11ff23d248e89242907f020403091d71ff648e441f8fbc914b09e413b92211ff520fe13c922524191fee0918f788a4b20e423888cb0307219c26840818a4a02040428f571d2a48e47e58ee31f7a05240cd8fd7231e163c9238fe11fe20cac7af8273107e3fec2c388a503da081c0c18ff70ff648c446585c3107219ec1a383e91fe9229619582250cf63fd41f48347231a48fa41fc19b1fae052492492231fea20fc1f4887b114a1ffc91f81ed040e060c2c18ff6a47f089410f86530cde06ec7fb92298b9e17d28c7cf571f96149491c8fbd03363f5c0a4808501023fa42c4925b04e6463c7fd922903da060c912d2251001463e0cd8fd7249248fc8c7525b865a0b0411d812902463fc47a68f790936033c1b5884511961f6406d523f83da1624196814904e60a4c0c18f791002209c425836b09363fc28c7c58d043e463c1608f5f05e604a47f081e906660b740a981b1237a09ba8c7c589065a09cc1498f7902523fc47a6849b019e463c1b552318656158c2b08ff91fea1a648e8912f8b9e44ba914d23f04493d7e19582c1047604a40918ff11e9a3de406784711ebd4166067810a8a4b14940038ee31f2a3a52292c5251ff648e47de8f5722a248a47bc90590b0e05240c0827902463f5a914c587029209fc82c8180a42b163c19a92149df707fc77d51efa3de2122912c82710960a6c7f845258b1a48a429252179072232c3e48088a41310241af472780ba0222292d25b1f7a48247f487270a4a3f2a393c3350b1a35fc018803922a23f842b283ab06f20d7c25484af080f101c1fb84ee8a4b3fc402f8525244a3f5a292cff100be02243e487cd119621ec41c87ff103e485c02f81490b1a060415b85250b0608ec7fb87270cde3f842b29230a42b00e490a5225a44a0222904d25b1f7a017c7fa8ff11f96482402f925f1fae49860948089006a3d3292fc05f0112000c8e1922ba3a63de28e1c05f04ee126c08587df1152470a904c7cd241221ec139922aa43b00d490e525d83da02f292dc1510b1a063c9088fcaa4b3232c41c91d0a4af491c2e18fe10cf6155c7fa5255823e3d32929c6ff0a910a6e03091f0852f0a5c14d82e2a4a30eac2e2524f904e2312926c1ed0449492e465888b0a5548a62b09228a49315842c692288f731ee441f48bb919222ea923c58f075615942e3520fa41e3ff2922d23f0b91097e243825f0dc9490e2b28fe0a4833eac771523f8d0a3ff291ec19b24773ef491ccfcb23b705442c89211031d473e90d8fd69e93163c7a483ab1fc20cac01c91ce9e930cd41bc91db08c63d2291bc14900be3e3e2c38f8ea46b09cc0c852338ba61872918c3ab0b8148be1488190a45b174c325522b8ffe4832914c5c30cee3ff2912c7c9119620e491287f707563f841958039069211c49118f4d1ff609fc913c11f1ef1488e1959222a44b017c0a487c90f9a232c43d88390ffe060429285871ff61fdc1d58fe1244700e41a491d108e21c9c7fc825f1e99485e1398277242e488625a8f78a43f042c067921d82523d3290dc73d1ff93d2623784731fc23d247a65219836a0b8a90bc58f066a0de439283ab0d363f849098ff8a42b3f841d583769eef3ddc41c521380724742393c039069247442318ff90ac61c9a908c1ff1dc5483e2c886850b8548360a485890301482e468887f0a2548262c6858902920cb43e487cf0f9a4824465882710f619bc445884b0ffe3fdc90585cf0d2e14aa905c32d029216240c0836b04e6125439252098b12052419687c90f9e1f34465882710f6222c42587ff06d605fc24a81ed0e4a14fc34b864b0a56173c7fb51f7857a2a8a8f8c32d0b0a12641b551d78e623ff28eac23b056d3f0e02d91d71c6a01bc035806d1fd23de47de8fc323aa0e347f851d5a3e23fc4196849b23aa0daa8ebcff523ee067c0438fcb1f7a482403d8fe90af60cb403b8f7900b63fc424d91d706d548263298655044a08047fb51f7a3ee48061d28ff0a3ef3fd402d91f700f601e47de8f790afa48047a69207806a481604492038f9e209c44e85aca40347f48ffc1291fad47f62be827720fe3d748ec51f7a3ee3fa42bd832d00b63fc404487cf104e212c1b591fb09363de28fdc0711dc547e63e38088a3ef3fa401a8f4d1fe215ec196805b206e224c464884306d6126c8fac11b1ef107360eb81cd05c547c60ce812d1fad47be43d87fea3af21248eb85a6a3d7139420551e983b602dc1ec84091fc200e41a351e3802a007c2a691e2a3bf076c8ef51e39fea15440ed8fe123bf102405b51d98a9a16b28ead1d50b59475e43d889aa3ab3cac44951d3806a046c7a651d18656156c8e7c46f0691470e3e5808922a23d5e7ca8ee2897f0cd41d68f56897b12f427184bea37301ec8dc51bf88ae12ea8dec69b0ade15228ddc1271e99468e2388348a33f44c48c7d14d0215456e199915aa31301740858003011145e613f907ea2a300dc0198e94a29b413442351318b0a128c1b55093a06e0184847c89b0112422e43d87cc855316640378378854f0a9c16b82a8a10f1b7c1188622a0ff052482b5061829209e40ce81811eba16ba82fc149033605fc82ccf7d0111415e2be80630301415634d872f0e49414e19a83728ffb052406782770302042c3fe904d91521f7a138c07506ed09b613882d104d9) (ReplayFast.packedGroup 6 0x21ec3ff8f5f1ff61664242518982a208042e981930c9209cc3bb86faa047076c81147f99c6a3f5c0078fcb1ef2017440f8fbd0afa3d248fe88010ff23fd441388c9113a1f1c2d780890ca645440ed8226a06b12748c4481f81022d5a242c7cd10f6207c3e78827113a003c2d691d90a96153c7fa8ff90d363ff439587670e4a47543704481890a12027aac055001e16b48ec854b0a9e3fd47fc869b090e46f41b185ff206a1b7a5abcff11c6a3f5c007859f1fd20f140308b571ef23d547fd829f1f7a474c7e1c149001e15ec3e787cd104e21ec44e87ff23b216bc0bf8ff50ca607b48f14f5580c2003c2bd91f10932212442189c910f6232444d87c710ca16b477b8089099a152c7f080311ea90a7e03b8151053e46da5abce351fd20184007859f078a3fc47e591d709363ef47e1921116ad462613d918910c715e4431434986560d220c0c14903013d260a4857d1e913f0e0f6800f0af60cb471a806106d6210c46487c7108a232c41c8089006245447e19240a3c718bc7fb859324593f0e7e58e35001e007c8f191e91f85475613991d490c722744628862a43b003c1d28151208e0a3c139921d1ef2462641387cf0fc2462290ec8c5113a003c13982911ff615e4431520b8a9e40da147c151051d47de0a8904705223fec24e91f6a41300d404451d3a3a602228b0c49b06d53fce02f8ff302a23ef27f9c05f00ba3ef47bc828f851e411a445c47b2416217212fc69b0ade097a1b0c59b245d020603d91a6802345dc81b400fa41202041be8ff30b1e0cd48b083611fe6222c39d8ff90e6a3fec34c921d0b0e3fc4031849d04fe1bf446288270fc241647a6800f025638d2007cfcb06c23fcc44587351ff6487413f858700c61cec7fc86991fe2127437e88c5104e1f84904858f01020df41cd8fe10216159400885c50cde19ec7fb8ff50aaa003a912c335247145868b08f78a4470cd403c84b506f148767f992090b1e0cd4040837d24463ef21bbc0630ff90dce27f848c86c348247f9858f01020df419a836100de0dda1b0d2251f7a3f5c904833501020df47f98e3500be066c915801500f23de413b83731ff6161c7f8849d073648743fe8fe11ff23d342b2848706c10dce9158023002a48c471a8ff32412163c19a808106fa35fc7f8839b1fc215941b0835f09fe0dcc25484af0e0213bc1e8854886e7482419a8ff301020df41b9523986fa0dda918ce3501023fcc91885651fc20e6c7f85231a4123fcc2c7808106fa171a90ec19b00be161c90e522ba41202041be87f71fe548967f992090b1e0cd4040837d244701ec1bb400f8afe003a910c58b0cde1712904d209244238d40348ee2a4433fa4040838f1fe1227e465889ea4133fa4040837d1fe20e3c1c08e351fc2012c04751fb8ab611dc35f48bd833609e47798f5e911702041be8ff3248a3f2a410c7fd2375036e46e88210599003e2e786fd117a2314465882711161f84295800f0215020604080db00ea3b8a1b9c58f06e5036e04091fb025a036a461c0cf08e2010407047fb88e6133206dcff301b602023ecc69b0e3d036e7f4920f1f7a162471a91fb01b61cd439d8ff11ff63fe414d84990d32212443d88c30dfa09fc3fd40dba3f6048c9078fbd23f6016c7bc8e351fd216241968ff109360dac42388a90fbe211446587d902523d3401a80cf021609cc160823b01b547ee7f491fb00da3ef42c48fd700d63de413b832d00b648228ebc49b23ad47ee8fd8e351fae3fa402d8f791fe2126c8eb920f1f79475e19691d6a41f01cc771519f894609ec8cf51d7833616248eb849384ee4832040cff3010238d49108492907f1d9c7fe4493810238d47f9812d02423f5c7f4883f1ef2124c7f8849b00ca0ee490d8fe0892709cc13b8492907f20fc032808f0036012c0238fe11e9a483c7f88fbd093616440c882732429488619a858f07660dda90fc151208d48767af86990dfa493c40051538e1e0a9a249cfbd02a2454a247c48f09ba124a8e7c067239d486e8dd9215819e11c408584cd0fc2209c436520f9fae09dc2c48065065a48267f8849b06d6211c45487df0216033c8dd51f58e1e12f28edc33306c1475e8f7836a9f1f16342e14f5785ba084241fc1211ef11f760208471019e0d2408588370a4323243ee40819fe620fc2c780810a9614848ed873b1ff215542ad8ff51fc20eac7c78fca8a4320fc90a80810a42146c7eb8f571d2a001c91c8ee31f7a066c82f808903da1f3443d87ff23ae06047bc8273114a47368e680b8a3b7020441f8fcb0b1e152c92b51d78a42146c7a4c277030120fe7a4921b1fae48f47eb8ff11fd2020428e851b23ae20fc7fd51d7a3ae3d228e1c33300a248227a4cf4924723ef40cd8fd71fd23fc404280610102147c28d81231ef2126c1b5884711521f7c92d8273243d3d267f48fcb1e923f5c90e80610102148428d80890f9a21ec3ff91db1f7a05fc771918f83da02fa7a4c0810a963d2400180351e9a3fc49078fbd238647d27a4c0810a36463c7a451cfa3e247bc7af518f80c2417c0f680c11dc520fe03091f109322124421887b1192230c3e386fd011209ec91540818102486c41f923d1fad3e3e33d85c4907f02047e58f8f107e473a7c7c05f1e93476c7de483f907e3fa490a808101121f3443d87ff1e923fec91d8f5f82923e3a7a4c7cf104e)))) (q (q (ReplayFast.packedGroup 6 0x223c2954873911a14aa26cc87909b121c643984d890df21d426c482590de1362411c87109b10b3641282cc8f57208c16640138f56004a3dbc7b700252276033920c85530cd4154429b871e0a6a138c33504e121de0a790328ab31d547cd41638ab2058a3b9c7510ee5002603b800880171644005420980e60822353c7550d4d06e60a981b88f1b1d4c3c647918ea61e423c9c7530f25063e0a8818e831b05440c643d7866e0f5a0bac14f02e905ce0a7817282df053c0b74171829e05c21aec33306b90d8e19983628bb71d5c2ed47718ea21dc23b7c7510edd1db63a8876c86f30cd41bc423982aa08e20b6c14f02d91dd63a8877486bf0ccc1af435b86660d6a436c5992445218e0398efa90bb0c5c764484380f6469241fc33323cd20e6282916a9043019c76c481f87fe0d7a2ebc2dd05b20a8a048c457096d003e0488121001d0d86329864683d70e641b0418b8f4e1b3c3d2400f9ef2062c0328fe90122003c771859d1f960766036815103fe063a0c5c5d70122003c036818b03b2167491241e583ca0b4c0f548018e1e1d123fec3ad0fa1003e2eb800e89a347448bf84d08ff319542d3476989b20b343b48876890b0e642424375866a12541ba400f81223de47de80630316003c2be8fd703b206741be8ff110420cd43fc809083b33fc47bc818b066a02440078fd703b23ef40a4857d033a09dc82b8801104e21b444e8ef70b5a3f842a583ad097e118c26687f9892a12741548ffa83b302440c5806f0b3a1f447e581510316024482382731fe23de41d68fe10ffa003c2a8815103161674048806f031e08047fb857703ee411c7f88d7f052e07642d387f91129076600786530caa3fd40ec82268ffb3fec24e921a8ff3232c41c87df23751f8603787d08fbf010424247cd8b2a1f423d7c56b23851dae18a91368ed32214412473980da0a4a397c82710011be60ce8f4883170244093818a868f00fc05383468bb33d742d5418b8316175e09680908a3f142c041418b9e9a003c7f4857b1fae3fc40c58fbd033a175c28f418b9fd2003c7eb8ff1071a3d342bd832d0122054403685d71ef2033c24d818b06d63fec423859b11521f7c91a90588baf0484048451f9ef2126c3fe436180823bdc8bb848484b306747af8f5d0b59062e196919e8123003c71a8091034e3f5c0c580611fe63fa20c5c361012238d400781a71fae067c7de818b00f60a4c7fd8ff1051e3de424e83a51f9605442ce8579208e09cc6bf819120b248543f08fe1104e21b446287fb099a1bf47fc84630d2e15bc12c86e70ed23ff20c5c00f1c6a02440d38fd70246062a23fc1510522166c0c6418b9ef2062c1b0cf4d001e38d404881a723fd06460a88191031e0a248cc418b801e38d4048819f1f7a483c71a80cf001e3fa41c8832d0122067c7de8151034e3f5c7e582931ff644c4251884711521f7c08582732422062a149c15106c1024671a800f2402024212fc479032721fc08fc8d110b9024671a85d71f7a017c0c980911e9a489c0488f4d1c6a3fc40c985d71f7a003c2be8fcb103e3f8408f85ad0b5e47642a786531fea3fe441f915101121f3443d87ff22f23fec397825e823f024439c8f4c812338d47f8811f03260a4c2eb8fbd001e15f424a92090f9e209c436889d118a1fec2d685af1ff2147432980911ef212d47fd86f90eee11fc7fe40919c6a0a4c2eb8fbd001e15f490487cf104e22742d681490f9a21ec3ff817f03da147c3e488cb0f5e00d4067801301223b8c03a80b88baf0a4c0c9811f092a3fc490e8e34890b0cac2a891a286f700e404441939f9638d40c9805b00be3ef477181ff000e3eac74a419386f6046c7eb8293001e3fc408f8e351ef240d47fd819306de01ec7de88a5150e1c3c5344193823e003c7f88fd7052638d47bc90351ff612142cc84a9095e0dec19a8fcb1afe1ce43fc851b0aee15f42d88ff71f7a194c10081930e1e1c6c32485d90bae0a5c2778ffd0ed61e823fcc00f103e3d547f047399c6a226c43d87cd011204c48a844859fae05447de88a512261c3c479437b9fae0a4c7f88e35001e047c24a8fcb1e9a48243e787cd104e21ec436889d118a1ffc3fd8ff9025e12d425880791ff615e47af88630b5a47642d78fbd04e614747fa865302a216740c9918901063ff43b387a485273fc471a800f023e12542cf8fe9078a0cb42bd806106d6207c42488431fc221ec464889b0f8e16b48ec80890a963fd48e19150823f121483f811f05263fec83f84851fe238d47a687f91fd20a3c7de805f20fe38d47f882931ff63d343fc8fe900f20cd40078579090a482440f87cf1fc2209c44e85ad23b216bc2a5854f1fea194c7fc837b06ea14e429b8ffd0ece1ce430c834d0dbd20fe41f90228ff301848f88f5924110a4e83f848524aa121483f82931c6a003c3fc8fe90b3201e482a80091ff23ef42a7857d00be481a3fcc035001e018484992090a9e3f0c7fc87f91f7941fe7bc8485211e3ef471a8ff100ba4984007857d0f9e1f34413887b113a1ffc2d691790a9e3fec83f8ff8a11f3fc4242800f0b3e47dc7f483c509362a0283fc00f0ff23ef42be87cf0f9a209c43d884b0ffe41fc13990550b323fa45abc32d22c11fe62cd829120a912163fc811b0909207e01c908f1ded121671a881f1f7a017c007857d16ae3f5c7a692090f9a) (ReplayFast.packedGroup 6 0x3ffc867819120ce067c0ee4fff80763a140d381dda15a44640dcc1d31fc9064670d90ad03ba074c0b886e90a5a14bc12681912332007c0c681b9051a0b8a0eec25703b93ff61f18a7c9ff7018c13b81809ff315c40b94ff7845a0c541524ff589b612ea7f9c52d02e13fc6179916c9fdb03e48a74feb821e035a7f4c04900da3d227f2c56702e13f8e2388348807700ec85641dd83ba05b27f0d10d21da159440f4f8b89360e1c1b54f898abe3c8c8c383489e9316442b38eeb917e063c0b9876b02e13ba62b98172807700ec7a14ee587763b8634385c49dbf15cc0b84edd83a605c2759cb5709361ed63da8846896701240b6440180de1fda1a2c06f0766023a01dcee500d200ec1a290ed06ee4464025808f075a43f48888edf06fa04847d9806509362d5c423904d20b209cc09690cf033a12cc83343459dba00ec7599005068a44640ce840120cd0d160248ee106fa218c1d983bb0ace419c88890fd221a05c42c481d31d5a0f8c1a28ee5824e3dca1a2c3451dca20da770c03b00d2023c0249005025a433c759c1a3032a4464431906688931f6c3f9403b80d244440938f73007644641bb90ed0082112402490050abe04b4867823f02ca1fcc3ed88c31dc11126034808f06fa3aca1bbc04b0772023a01dc1211dbe44440938f7303d643b4034804b011e0eb487e832d06fa3b9c756803b1f6612f40678b5700ca126c1bb8845120a419c22481ff1f113ace0348eb32232218c833808f076643f488883778b1204b40908127219e3ecc1bb8f729d673b7c75991109dbf15d42be81d920cd3ace7738edf1d66443276fcedf21fa01a41d8808e9dbf15ec76f4ee7812a01a405d4edf9dbe3b967958b571dc304847d94edf8aa2224c81b4eb39d5a3acc329865922363e2c8564edd825a433a75fc57d033e05fa20ac05f033e4822207c40f09be10521a2c041068900462a880111a593ace7a48d2c8fbb118435180d681bb22548c8842b1e0d024e06e806d0126469c770409381ba024c1be8ee50fba3ba42c081211d7e019424d8b57108e41340368127025a3acc76e905904e609ec45f859b1dd51f76772832d00da0df42cb88bf04e6049c0908eb31d7e019424d9059209a211c5ab851b0af61f7477383b91dbd2d5e0328b569fbf1b0c2a44fd78d32474437e887910793f2e28a8fc3904621fa7dfc22d04cd3ef62cd818e8ab308d42ac4fb984160b8a7bac1b50a913d368bb85b09e9722542d34487890e0d8a799c5370c313bee8bb85a69db31b5c24449c788863cca410c3e11e0d0376049837d01ba0ecc1dc8ed91dca3b8476f88210b12048475f849b06d6211c7b089c69d2b11c426649c7824e13342388eb2868b11c41a2472f8ac6163439685c281bb037477246f9862e0b8a06ec0dd01260df476c8ee71dc2271c41081211d7e126c1b5884b0e5e1be474a4ec98a9a196c2d34e8d9ec2133a06ece8d1f82024c1d68fb91f7e03740938f4a81bb01043ef8471107a1f6c0908f75019e0372746c093075a3b9c7728edf1d1a3a560968edc9d1b15f40ce8ef703d6224c7599157023a3afc03186f88a4b14943ef4d7f8a9e16b2696c03f1d91319e2ad8348938f15f42c48fec81271ecc7a68093008a048475f8ee51dc2126c0328127025a3acc7cd8edd1db209dc2c49059229a0daa46ec045011d0dde24d83768fb311c477142a98b1a1cb43ec42759afe3f1a049c0930242003c13a8e8d1dbe3afc77283e305523b8424d8c67024e3acc2388c6d09fe232e24584e90819119e036891284eb237403788cb1df63f8c1ca8ffe812704847468f4d001e3b940498ee70aca3d747708e9524423b6a049cebf1a5a0aa4770832d00ca126c2bd89c706d62114423904d1ec2133c2878127025a3acc76e80cf007641642248275099a024c0a184670fda1362154cebf00de0aa41bc8eeb1db209fc24e8bf918f20af41534f9b80da023a2d8c5b10a3616ba7bcc8930b4d3d7e243915a8f6701bc3d94f4d801e3d347ae8ee1070e3b927aec06f11953d360078f4d00de23427aac3d3013d3d3600787b311a13d268bb8ed29df70e7c1c98fe49dc73b4c2a88041112a46441a44ed38aa216aa768d1ef11393b261f18f069d8f1d2434d87469d6309cc3944e95882e3ba2468c8d11fd60e247ff4e3589c612326bfcfcf033a3ed2489c2010b2e063a46ec8dd1fd60dfc7f148dd87260e1c7ef48d1873e0e1c7f643798b3a0de2465c58f06f1030603880c0919315f483048c780be417a462c391212503ae0a780ea8f631d343d848c1862e3b1a1a3c32b068d09662be8258917b017c45e48b180ce475a454c19d23f92296178903a91231d5c277481f8666207a447c38d2415223619991bc8927019c24948858e9a3ac2441c7511da521ee2138ed08ecb1d343b24161828e05820b3c14702cd057e0a3815e82cb051c0b2434386560d0a1a2c32b06890d2e195834a906b0abc8ae436b865a0daa0bfc14902fd1dfe3a7877e8ef71d3c3bd47618e9a1d823b1c74d0ec51df63a7877c8fbf0e643ef47ed906a1fb2429c8851105209e44288528f9f209c3e747b790f61eda435c87b10d5212643d884890a322c4428484d916221323ebc8b10fad204e46388129047234441147ab91a21eaa427c8d1109d209646e8824902b237440a487991522302009c8c9002514ae448852a90eb)) (q (ReplayFast.packedGroup 6 0x487627e8762a4371a8c83f520fa41e07ca90bcfd5215e48562b6816ea4231c243c8520f8fd62032906c5710ada1dd2905c1ab038d481e2f784fd0ec9481617e9192910b13f444252018f36190481e43ef87960fba8ffc569246547f6183862b1155217e42f847ca04b061481251f98c1217f42a451f7860e1dea8f4c2ef0d6a1d828f3c5dd03d10c7e15a831ea3c715ac8ed51d7915a1d828eac48d09d210428e9c0f90919473640b87e6a38715bc1af51bd8b2e06328ddc6410632084c0398216a36f116c06b51a7832e405a8d2c62b0ef9468e8a58760a33f15b40b9518f81e209aa8c4c457097146061e5841ea2ff01cc01751798c5a22aa3d8c43d0f6145ae3069192a2c3235c4298510915722ac3be515da38e107a89ec313227a1dea829c59920a5456e3a78635083e215c42d87c110461fb4471814509421dfa8a8c8590835453631a877ca26f1bdc66851318efa216420f512190be11e288ec6f70ef5203e407885aa23716643f04827904e235a88cc57102dd44461eb84eea21b014c0b650fd8f821072876c56702dd3b3605381431d9a433e3eb87e89eb3017c1c7858901123d641b550ad88e201048c08348a127159c7aec04902e10ece1d98f5c889305dc120844881a7034c017508f8b1205fa3b4c4530ed141fe0688238a0cf07b482dc0712399415e3fa908b1e87001c044403180623d0c82b82072159415e05f8f42890b00d49048f770909319e23b8c668137005c04d905b02e507f603981fc890707b4241503b8afa3bda811c66d0b89401603c84ba9fff013c0b84fb38aca49427b9c57320ad1f2602987c89d6b1a7c11c4ead80a615c413281729d0b15cc02b83628b5f114c26c4375913616c20c8c037011100ee29f852f0dc900c601d8e8506ea419c02f8f4303221f1c8ab80312232463c75f43759e860dd47d980771d6a42b20c8cf731d5a00ec74280071ffe00ec7428f731d5a00cc0c8808886eb3ffc01d8e851ee63ab4019819100ba02247ff911b006244642bb81912116226c1ba910d0cb216ba1bac7c71e5640ec8028fff223600c488c857722222d5c87e902320fe43b41d48374a0ff422c44d911b006244642bb81911ded0dd63e58f610ae6015c1ba91daa0c309740b9437588c63ffc1ba84cca0af015c8ed503b806244642a9803b1d0a01747ff8f731d5a00cc88d85770322481281ad1771e593ffe018911900763ffc742502380ea3d0a7b9c031223200ec7428f731fff0e948884ffd83fe3eaa7b9cf431ee643f403a8f949fc30ea440f4f9d8376089a7b9cf43012a00ec7428061223600c488c8577032204c47b992090f8e3e748338073017500c601890ac9ebf01c405d4eff8aca0ed440f486980aa3d7a40fc051103d1f262b3855d84b605ca101c07b1dfd05de120817683bb158c39b85c083af01e43fb40e18abe3cb2067c58f040500c60c88031019e443443480e10aca446c20b90fd0b1e07742e241778aba0592070d10d1d5a00ec74290ed081e0e5c7fe40cfa22200ec74280e100763a140188ead006605dc0c880cf21da159414685750b22419c7f08f42819f00ec74280311d5a00cc0bb8191242e075c802855f00763a140188ead006605dc0c880cf0f921fc41a38f2290d321a4886837d1ffd075e01d8e8500623ab4019819103ae408c2ba859120ce3d0c0bb803b1fc23a12811c56710d2443434385c510d244340eb8fff80763a140188ead006605dc0c8911b075e43f42c08f4310c6419c7f0d1f91f3b455c8c7817e90d300ec742803101863ab2146c687076a17120ebc567051906e61e885da82bf163c2e240cf80763a14019808906fa0e140af403180763a140678031006e06e480240cf82ee064401d8e852046419c06787c701120df47f0815fa1fa163c1388f42819f446c2c180cf219e057c34381770322455c7fd817f1f6607b41108f4303a6075c0388f9c889321a415b417780763a1402f8ffe81c30a341cd903a819f04a47b9815f0d0e089c81a81d3200a06ec01d8e85006a44440c88177019e1cec88e855d08e60914791844901c105de01d8e8500ba057c3438191223605dc2e490fd06fa16040448f5916ad3f8601d8e851fc20e1402890eca08f07b4463415fa21a057c7ff8f432236160c01d8e85219e064404a904720ae418487e8075075643b401c925d118d418620b911aa0af415c82fc0711f29415e0bc90cf1f660a9c13b8a68a08f00ec74283a12221057e0af8fffa046419a0afc03b1d0a44348238fff03a6401401b81bb0322446c02f8583011200ec742805f006e1f243e387f122ae3c8c0af81810aba08ec139911d0e760b02823c03b1d0a0e5c146903b8aca43b20c8c191002a005c05d8f42a06b048c7d94203875e09c20c8d11b0322080c756428da2220df401d8e85071e0e8487e910d0b1e3b82101c28d21fa3d0c01d8e85206a446410180c3221940d603a803b1d0a067c83390ad03fe386e2ce818e851b00ec7428e1b082e44347a182032232067c0d381a520ce433c856900500e607fc8f0818f05120a34296817302e2095c819c1cb05c5080e01d8e851c3642b44319067032e066c80290cf0ace05cc0b881d103960934171820323b9064601d8e85032240140d281972232419c856902390c63d0a7f0c03b1d0a0df41c583851fc13ffe11381dd8d0a44820c8c03b1d0a) (q (ReplayFast.packedGroup 6 0x452c90e932b8a0e3282994c2bf19c54c9e0d885daa64b1fb4970532386060c045be876b182d17362e68ce2a6430ab41924edd809e3b7298fc10902814c76078813aa5670bcc07f80b5027548762f2921c997703e424745cd99ca315c17585cd057e4acc2ee92ff19761d8c46c87c3261f2ab4973930f182d32ee27e84fb19424c6465d531b815a01e4017531981fe4c4a98bc70323dd4ace62b82bf155a4bfc2df8a3514621d143759315182e0c0497382b3105220ac40a914b05062c844428ca1088a0bd48c79257045e3b7c9598121078d4ace0789257027604bc02480ad25650a0e51a8a31231e08a416b82dd04620a0c0bc817b16fa4be410e91ef04254c5697f930ea6270d3424745cd99ca315c3d282bf0b9a4bfc17a80f124ae4ad409d530f845a463a517c549260a061c15145cda61e315c1be87490b6e16f455685cd060a315a2e6c7430dd60bac51a8a33145e28c41918829102a463c1148231045a152460b872905660a0c24a90c902fa133c2e6930b21a243544338cbb0aaa4c46355924aa61f315c97fc2eb25fe23643e1930d860a0c8a985c45725ed4c260f281e9035a089297fc6a90dae4bfc3b0530782ae0712982c7030e1a1522981c0a7038d4c060988266a5ff13ec65d52fd81e20bd409d52f985e64be297dc0a719414be610e816b254706b40f151ef8c7618fc2a44ecd861e3b328bcc31122f10a663a78298a0af0e948f745538b12154a242c57d2545058e02f9056807b00f40b1438987321212008c389002114961cc852481d70154075528d8dae4a321adc56f06b54bde28191d28ff315dc3fc522f862e48ba97ac457248549de2139276a31f0bd48c7503b833a40ea20ac3a508290a362b2828c9f1701947c54f8980863e227f1c0411fc5477e02891dea23b0c3488e517f85ee45fa7fec0731ff9237603788dc81c3010c070508f80ce423a902c5092409181e2b88606a3d313ec8f44fb38b1e3eca903c39b2425319e0208c6684ab0bc490340d184aa0342243c56f090d3b7e02b8edea4bb142492e437980f60de243bc05710ed4bce3a882fd0eea18442ff84ef08ba1522978c4f50872145a07ec0fd02754a3611680ff25194bbe189877aa4d70ba418e435b86b6141c93552eda28244e40a0827b0ef54bae36b848ca5d3347427752e785660c92972c143219e032a971c51502661dea970c3cb09f2136296fc4db09c6474e36b91d2a2ff1b443b740958426085c04a917ea5bb109406452db8e0e1d0a240c0550902478a96cc6170ee54b5e18c86410f1d4b563638548a5a71e443c682ff0c4a45740a152538e0a494a202c3f5080a13ba968c0390aa22312916c319017d480e8e4813e81a3034475a4ebf80be3afa8f7c5511df6484a46ec3b111b9121e02a84868ff315343fc4f118772100276dc59b117d3ade021855f0691154e5ab91ef1ff506460c8812d1c55064675b8edb00be15f42a9920303213ade02f80570ae63c440b9920904b63ada788c57d2116226c7888ef71e093c462be805f0f8e455c75f81ed2116226c8ec85b11e1e194c95f8f090cb248b478852cf9c563c340cf8eeea59b3b6c77781971c554b2e2ca86468bb317640bf52c98d9e1dc2963c3fd0c314b162af804325893c8e021855f1e453e360128f8ca58b3cb48c38f22a5871a6c2a452c18aa23cb295fc3a9257946a68d48762a57b0ff441f52bb86de12e295ac04f25694a4e2b0873d25254ae602b92aaa56f22dc35f51fb8f7247ea95ac56d03be05c2959c08b005d4ac61de808e9f1f1cd47c752af8cf6158430e415f8cf615840af52ad8b26192a955c1d5244541862b890609dc3159c7705159a2b23c8a954c4bb23554a9e8308173254b096c24652a38a9a067c2d552a18b4e45dc6964e1b80f6386a403c807105d4a7e14984baa53b4504419522d8b2a48b294dc5610b894a6638384b691630e3c458529789363d62941c56b00960edc9415295822a1c3c15252938cee170a948c7970ee14a3e36186a6a51b0aec135528b803a1522944c58b0c8d4a1e23789028a7f14fc3104f4380663d0a1b5c06106d54a16199833507854a0e1fe835ea0af066c0444163a0ae058a940cf311e5949fe1f4839d1e5949f618283209107140417b88828f6b12643da91f08c0f09740b745fb8bf6181c2a452058f3a481293dc79d05fa142492e91930d8649d2416c321102e20b2080c1010dae123a93cc457091549de27a83eea4eb18142fc8548a4e71b2c36d8548a03706ac80d52718a7214b4372501b862218d480d526f8866050c8d88518a4db16d41b683bca4d715bc43491db24d302cc09d526789d2139425d5265828607268d88514838b072416281c4a4c711342075261a0da41cc1cd8e42a4bf0e5c1ca8e82a1d7438c73283a321d5497617e8770a4b71424902525781e209b2905c2e9241549562b4861b0a7e1b9a928c57102e90866383850b0f21085610c82d90429493e305840aa493114c41252478c824902917c71b245d2ec65d882af17f9491631190b0a48703cc24551fd885247f2920c3190f2544ae895877aa47f21443f4523d8ae205c291dc59b031948e60d588a4a46b039406bc45f01ad48ce03991e083e706ac0f9485f90be234a918c62d245548be08a82a4a4570c4c3be522781e2099a912d0770ece41e2911c56d02e1203e0f9880f083d) (ReplayFast.packedGroup 6 0x314c2df879b0e921d1c36b86d50d8e1c1c3829253187a47e462381b10c7206e422985cd18622d349928ec28d1b0bcc16b82d904ce053c8fc85490d1a176c0e984df02754e0e8a2831ca7031aa43b04ea18bde029c750530185e6073c980536985e60c5c116875301e2463c171826702d6073c09d85030dbe14e438982a326d20a929bfc6df04d546368c685f4a6fb136c09d523d85ea463c078813b04ce02cc91e537b9dbe123a9bcc2f51f754dde11683190ea6233a9bac6a9231d4cb627e85ef26594b8622992e0a6e71e6c96b87050c8240f418c81ad26794dc6081812ea6df02fc1118f14a6db3b04414936ba2823b0a9b4c077031d4d9e0d882e2a6cb0d3c99f536385ba0b4c7ba5361886a032a998c3c326620f129afc22d0546061c9b0935d26be16f43a253618daa1b1c9afc2f51ee94d7611886a6a3f747ec633535b80a605c29acc92b125e152250fca1f144615229abc5e716054d563548744a6a71d8c40a88d8a6a30bcc07f85030276077c136451f8e0e147a97fc6d525fd4d268a08142a53b25ec159890a8d27141c98e46918c86191418c875303230bcc467916f046215220c1d3150506060c0c88f050d22087c348869315de2d3491c8c31088a4d44348929d15de2d3491c8c31088a4d243474693a53a2bbc5a692391862087c2228693269316d453a8b4d017e0ae45f7818d02f63bba94ecaef169a06ac312920f9d860c3c907469195de4a7434885dd0d0219ec9aa934918611a4657788d518621a4422286410d1616fc62948d589fa17bc46a529da6a6190494e5353a6a617745778c3126ab13f446ac0a7110a2354428932aa6a71904577935318624a76222929d18a54d4e320831905e21d4c27e85ef014e1d8c46a885105ea4d4c34785b5114a06a47c1933ca6a710941f753518cee4d229a7c50702754d36050813aa65f1c6499753498a0e0bd4078812d027610241e3533d8426079410b52cf85ea08b48eec3190ea61c643898f75a2de3dd41715163809e3f928aec64f02753d2605f8f149e7302fc9674b4186062d02782c2ad0e4b0c94331c829049b450497d41e580e622fa0c8c19103ca183c618824d03aa1a0433d821d14ea2d3418780bf08563ce497281a5001d09363078c3109fa183c618842b079617741268663235e2d3476187e5109e0fac19d87250cf23c22392c3cb08563b0c3f487c1083a0d943eb8f490cd301fc1e1424d8c1e30c421583cb0c4a19045a6915d1d8507960c881e50d22458c5a68669061e3b0c3f487d710161f0478280bf14ea1a2c2df85b5049a0c5c5f7818d02f63bd42158c171861093617987530f261e3c285824d057204a43924f05969a29d41798425088a477406480cb1862028403f83cb083a0ae4094836517de0f0c0bd934d03de06a40f44669a2c62d3453a8625061e3b0c3f4880b03ea05ec15c8bee83cb06448b18b4d03ca02fc76187e90fae19a4348c79b18a519a63468691084a11141da8c311e1e032423fc3e91e0907968b18b4d0c4a02fc76187e90f8211fc784842b03ca30c223fc425088a107c1e58c3083234d242ee85fd0c12064433481d50d0219fc33d821d05d60bcc15680bf08fe0b5c17f831d1056452c094826f0d521d7a23fc2f30ea61e3c8b7847f20aa494a94ec5bf0f361a4a5a0c3011681064617582ad0322198c15f91af253902f67c68549005602f28d7c319235d198e3a980bf063206b499e91bb1f2906461be86630cce190405f82b9025a46f496783c7078a3c2c78681911ddd4d1e11882e2a0ab0ccc19a83bc8e4b1c9482a823104dd4a765bc934706064a729a6c1d31d0a140c09d447f85e61d4c3c9878f09b6142c23f916f02460ae4094812d02764a140e680b1015608c4117802f0e4a166403e5349857e4d229a5c42b19394d268b182ad064a20a48a093479d862de28b1c2f30ea60c6410e81ad22c6078a819c12107890936179824d20654d1602883628307060c9a1c2bf18a51a863508548a683100c225533f878e0ef403791aaa15f01b48f04183855a0df417590af0bba0afc3d4933f064a20ac8a5876309f6089c094812d1ec63944853803501c622e40c1533f8bba0bac15683251056452c3b184fd182e327299ec1ad05e6458c0f0533b889610d484e50af857e1ea48575339869a102a998c34f089542be9988227215e0ab4192882922820ae499c85e716394ce6608830102854cc617582ad064a20ac8a59331044a336c90e81e519394cc63a9831919b64cc490e8c9ca66f0934171533581fe04ea0f2c2f30a0e02d409d825b03c94cce3228548a66306b417980b5119e09340f4532f8e2615227a4c42b0195173632081ad0632087410b85cb23761d4c2e680bb1f2a005c7a481e4a62b4c545ec532d814e4cae21583eea65317bc9815323836206e298acb9f261f0bac8a452ff8e921d0c2de9252915b0c0445652fb860a050a60bc507182d3abe17c80b503cd338e32181b8982f0be405a812902751736320821d0d190a0e5ed8ce319ca173499484f118ae0bac14185dd0ec623643e192ff261d0a0e67285cd2652138462b8eaf05062c8499582eb110a229446c82c7102b1f0c191428398ae4bfc2df82eb26460c8c5568829102a4c543a28c170dd60acc1414eaf98ae33943d28cdf265a2c842f381370a0e4bec757532d89c20bac99183231056))))) (q (q (q (ReplayFast.packedGroup 6 0x4d3c61884fd18a6050c96a92e50fca1fa43f6843722961f5c4058c23018a0f6c0f7808d01420f941f184d9058a4cd43b28c3d06c611ac7a853db886e4b929ecd02f1c82021c0d38c230b7e41929ebd02f1c8206847e253a785e605a49d353d5845a1c2415153d38b5e315297fc2f305c64bfc07a8f92a78f172c31293c6a7a346f491d878ea79f085c1088597279b01b445f53cb8c1218ec31f91ef0eaa06429e4c62d278f050c9e2d13b24554e8e18c93a2a5f311bc85d46098c124be299ac50326691bd637786f51ef345547bc53c3a476210c8f0807709794efe71c81991d054df6116938d0ed61d549be53b585d61d829c8c71b0f292d063688b1d8f3a49722d7d3910b5e0afc9df45afa72216bc07882f70a1204ec5a083070cc62c743689257256a1dd29c8d3c50b5d4d7e07882f727854c0e375913c997306ac9814b7b8c1a1e748bf45afa61e2d042d78b1f05d24e422d7d3b5057e03c496a930f05ea4d3c64f8a2d14522d0411d935f045a4a348c78cb90d8e4df42d78b7a87b703141ed80caa6fb08b43b583150eae28ba2d7c4f9060e1d3c0a187e922821fb489e87d7101620a43758323064a0b140f78179117a0a9c06280cb022a0f6c2d78ccca6bf4c3c5a08c15060e4df29a5cedf04d94c1e36b80f904d92d069a582bf16821b4417b91dd278e2c84174850924ba1dd4983830526bd4f1e5a093c585ee4d2c36882bf01e24f0e28492570276077c3ba51dd8da21e5c92e4b4196824c3c8ee930f182a0c049bed37d02854e8e322864303212d069a582bf261e2d0411693a30da2463a9d1cce516f60c5c3848303054605e476187e92282202c41481ef058a0c8a5a0d34b057e2d0417a80f127461b44284925d24ae04ec3ba87970142077c2ee8b7d24162c829d4c5e9193d4e8e9878c1516822aac15993a2a6fb450441492e71555477611682f527520c54171876b01e20ae4133918f0ae2339451691dd0546082c9be535f900a4d7a9e0c43527714d2e9a593b4963b0c8c1748b1ca6974d2c9dfcb1d277b0ba48a453bb80e201a4097534b81e20bd4284813b269e0c14050934b277345740a153b7858a07ba983c0f105ea142409d80a10bba1d9c98353b5a61e3382905d20b2692200a9d1cb7b27464dac414831d058a203640681eea767459431b53b18c221dd29d7c6dd26254eb62c890a8a75710d406453a98ea61d4467253a781ea099a9d2c60b0ee54e8e555817b16f54e861d28c7ea73f4d3406648b982260dbc25e40e3a43e086a06fc8b901c6000c06f539da0924bba9cdc4dd09d2104a9ccc21d035a0c6432092d7267a166c2e553978c4a48aa9cac0f1269d4e4e1759391860e451a9c7c4f126994d9e3ab9366a71b0bcc0b586d504d14e1e034808ea60f4c1c92b534f816a4d3a9b4c12704d9203640687eb1d854d7e4158322a6030c5c11682f30ea603c49b482e30f361c24980904102754bfe17982e304ce05a47c952df8daa16e43a452d582d61b5413651e78f3640f28b4c42f22bb45a43f4430981424d3a165c86d025d0a1e217836708390a0e21792e483530c748a181408307115c8224085a61e17346288183262a0a0c0428aef050e4c3c98a85cd0506060c0d4808515de31442f382cb169a0c5c4d0875306121c2404184e326bd0c2662885e70f52457492082c709b61a4c21a87d501920bd4078934c859706ac34987e51d8506a60428aef18a206a4143c6250f7906a65f78309063231440428aef0bce0bc40d480830f1e1ea418592df028630f43f284fb22961d8a0d4cbef06120c64628808515de179c375830b22ba147c623810902821f943f38693102e06a4165828702f2089c109515d98a21ea492084db086a050c3f482f501e21f5c8ae4309969a0c240428aef18a2179c5a681ab0d26233e3f281428d270bc440281c72652028461882f50d2502166288753010a1dac1168317169a0c3c0a187e910164da438482a302f218bc0fa408597de0c2c9c380850c4a191432188cf18a210d40a187e90f8210841b288af133a2684972807f18a6479c2cf865ea3cf1d1499892d4919f190c4ce89a10f024bfc6294085a70e0c645f7830b18a226843a9837d010a020c3c784e50f5210d496f8143187a1f943f484fb22961f5c45788cf035a0bcc06480a1271a1d14354825323ce1d729c6c1ad0b3e16f42db8661032217742ed538b845e233a042cbef0616050c3f3881718a210d4375831903da1d4c53a92e5010a4e34920850b27154e3653a86eb063207b45f7830b0ea61ea428f938b988e04249c58229119d4e2e143828502fa231a9c3cbef18a24e1c5a6538983de0b2c1435387861618bc76187e9101607d40bd8a74a5ff4bfc9295385a0ba3ebc13b90c2904f209c99652698276029c91ec507186103ee07d92688d171e6c3a345cda61e26840c1931505061734345923d0c824df611682f501e2463c133857123ba05c4041804f26f948f61168aef169a48e461891df8a0e48f2345d30f0b9a060c98a828317de2bbc4ce89a1270a2d3418c86410616050c3f287e9109e1f5c9968c3105ea03c428384450276028405980ad247a0b741178c53018a02542df879b00fe1a2c8ef83c6a70b0bc43a6923903560c2461882f501e2141c09d8ec301424c963f288050f560704114815704cd17369878183262a0a0c4ce89a10e9a) (ReplayFast.packedGroup 6 0x45a47614b21a76e2c842d78b4d1e66026c5a68aef03560bd49d2903918614ede2d78c56a0730c4431a842b0796203a590c09b26060c3c5909039035616bc8c78c5504521d3417882cd028540e6354903896432bbc58f8b2105d64c968a29394a0730bd404d85af01e231545a68aef18ae1d3417881ab062240e46188507027602849928142a74f06ac71f42cd8fd60b329d1c8e50efd4e7686780c4a72f14143058774a72b0c1c1915373835607029afc70905494ca62df8748a60716bc5a65301813616bc577503985e2095481c9328a41f16643904e3f8c5e483a71ec1a3202d38be71e8e2f034638fa97fc4eb09c2122a970c70d0e8d40d61f49034a34f16bc6294fcf8856032204dc5af01351a363468fcf234e392a346c68d033e06947da409ba686026a747c30b25c9225e45088968137026c2d78e8f26bd4b76034806d04213d3e08890249e1b2d3462b93c918a13b6e179826503be04ea747c6d118a51d767289021032e3f52346ce31033238ea1edc53b0a82191a19ec5970c910836189822d05460f6c37581032739026e2d7934327a6026c74785af26ee30c427e82d7231e03c49d3833d041a0c5490f899d13420bfc16c874d02860f2c3f2882308a2314c36b8c3d08a6311c3468077053e043c25b802f09ca02ac04f468da43e04bc25e806d1db50cf62d7809b1d1e0c647a78e8f0b5e4f4c04d82ff06320c545f7937718620bcc16b80f104ce463c3548f0d18ae050c3f588e518a64e5c10a86d71d0a1fa43eb87e522961fb427e874d067a1cdc3ae85dd1fe21a3c05092dc867b0b5c8c786d7187a29d44d092e10d1a308c043833d1c891a3616b918f0d8e0bcc078826702d616fc1e187470b321a32970c2d7231e1b5c61e86c705e603c4133816b274e2684034808f0b7e1a343a3870b25c2311a786c4fd18ae08740ea8c510f4a1794868875d25da2332747c5af14ea16bc04d8f0d27a61ddc11d808518463a3c17f937727b630c2786c5af26863c340bc85af169a026c17f82d727a616bc0a19377231e1f943f48c310d52452c40584fd276e1d82786c09b1e1a0ae418d4f339c523142786c5af1e1a315c4ce89a101360b6416b82f306364e9c078826703a604ec26f8f33021a044401780bf013d3c362d78c57169a26744d0809b05fe0b6416b82f3063638a40a182b9231e03c462887e904ce1f5c0b58a751e1a02fc9df52c38b661d1a799d303054d3c3615c82f300fe048406282a701421a6c0f3933523f21c3436f4eef88ba1c04363935c9dab048425e4d81823a09aa04dc5af2686026c6c087530ed616bc04d8d8117de0c2c76a86250c82314421a93949dab026c76a8f0d1dde3c3404d85af1b024dcc6294eef835a085c03982f31f2a45b40f0933d02d64ddc7994d819daa16bc4ce89a101364b0c11681870ed63bbc53a816b0c124c043d28d80a58716bc4ce89a101364b0c9e58ed501363c342d78bef243e315c0d693d3267a166c2c8831302861fac4728c530fca452c4ce89a1223a311c9bb92ff09fa30c297fc1ad097a043c3a286a90eba17747f880b101294b0e2d78f4ea46744fc6284f0d8b5e026c10e8c5114ea3b5410093d304763c343bb87531d1e4b0c623876b24662fba961c51f0a161ea492052338616042491981409e1b16bc04d821d1e9d3b562d793430b5e026c0d68f0d0b96084431292c318a24bfc76a8071086a0f6c5f7830b272b050c3f487c1083e0f2c618937785e64e5297fc7e718ad4b0e2e5899d13424f2a919c7e90fae4d82786c5af01363c345f7822d05461bac9bb913d18ad3c3604d85af043a314453a93d304760c2c7a787771e193d3e628913f18ad3c360a187e90fae4d84747c0871d1d3bbe3b587550eae152276ac1ad05e61d4c05d8f95005607840b593a28fcf0c4c9e343db845a0a8204dc5af2686026a0c7c3c3088d062646691392239026e1ed85af1daa26744d082f314ea1f9c777822d01e2463c9b3826702d6026c03b818925860a9204dc18f0b224f7c04d8f0c9ddf29d40c692330b223c3276ac5af07b63b545f7822d0542268453a812127ba044408692fe9dab16bc5a683db05e629d40bd80f11dde4d3c7a78ed500e201a49b88f7a9dab360c1798ed51f560b8c0f0933504a630f4742901d08ee403a747c085184538ae7158e8f01863c22980c2f326013c367158f0d1e054f7e6798d9b034e36923f3d0af00da08b43f34f0d834e3c329eed3dd1b35026e04d80b8a7bb360c0cd8cf2a7b302fc7814f479e8e170c2c68794a77f3bbc715819b1e050f6e2d7934307b54e269df8e40a6ab22842fa52b38a064aca980c16b0ac609a26c0cdc31c2a068c6c051cb9b863854824c1a71a153d462e18f470b1a1e3a767c07f025d3b16189911d02124122714c30f2791205e685819b1b3111ae12882e287b716bc1ed846b045a0bcc078826703a6072c8e547e7831e166c3b2c121054911ae53a8bef031a42bc8f092330b2201dc23581092786311a235ce291d8a069c76743db8b5e2d34187822507b62fbc11682a305421bac081813d0fd6239423586350efd11ae2d7930118ad0f6e2d78a75044a2d341ed817b061e4f4c2d782f301e24d3c61884fd18a6050c3f287e90fce452c405881703de0b149b893890dd64f643b0868526a90f6e2d78a75169a01fc0bd85af061e4f4c3a682f3024e)) (q (ReplayFast.packedGroup 6 0x50de36b8fba91c30424470542f810a2ab6a178bdb155a4ea462b5435856a4e0aa19c2f9269d50be042942f227e2f52a18c12d078550be89f8aa718a24ea617382b5283d03f628182f9016203f290bcc9b21853d8e18881429d4b471c9f341c3a296179c90b875f048a070c7b181bd02623a9263ed119242a1ba443b910d18f9076e0ed813aa4d349a49d48b1ea85b0b9c1748ad4a857076c11147b185d61ec2a14c2e70645509e380845d096d5096380870b23f13d4e2cc8f52a847183c7575421824e04ea11ec36d0899070e40287ab047a070a9abd269193e2c7c2f48cdca4d349a42f29356a4d349a458d52d985f64b62a0fc3052705507634f809aa8370bec3618770a8330bec171482d855e20b2a06c4ff0826503420854178ade1b92a0ac56d0c31504e01480230171504638391bea81f1c243ca540d869a1132a05c69f0dc1502638d91bea7f71a9422f82389827314c9fd8c12a80f08d4151540584560922230c4610d4d500e7288ea50186427251ac44d146a4272016c545005a08e2a00c6ad24954b2628092c8a7cf0f2c215841e96ef2ddc9f38b7c96ef18d43158b76a7ff08cc15253fd83ea20a29fdc2af17ad4fe621a841aa23b450488e53f7871e162446353f5810a48e45ea53f3a78230429f8cc5124722fba9c8c50527214fbe9e08cdaa7db44fc5ed53eb8d361c829c8c6110edb1b343b64fdf862e4e423b9c5050ee61dc42ff86111fbd4fa62c78548a7cf18bc66f53e58d9e1db28a1d143263d4476414926a91c30c3437b88e122394f8e0d6916d27c3078c9edc04f0baf159c0b941f783ee175a0fdc7530e1240f40fd82e3046a026c3a185630e8d07d68a092ce83e307d416381f0a7a712743bd53cb8e1e04548a98e1b097920d675084e91d9520b64168834a78f1b4c362809aa63f0c2c98f51cd834a4332774c0571dd10a160848285239a05029e2c5630dc14cce83e9211a4222e4415a8beea4230ac41598b9ea2d338a45ea48a58da61522448c1e703c61b060278ff88d7b22447c645af86720ccc244404d809e0134133451d8d82147435e44f9860e469204dc643266502160429211014216bc17b809b22d22fbc9e284f9114a021227cc5af0136021417b921122d22fbc05084f9278b48e46285169845a0ae49c744f98b5e02144418c3d05ee4e9461884f924b6177490880a117de45a479953bf9f2a01d403483c0a76f02ec7814e919d2e09dc748538f82623ffa64dc4350856326a9b8c01f002a02da9a1c31302814cb617b86dd0a021dd298dc31325d94c0e0228f9aa59f0c4c0a14c7d89fe104c2748490946b10d463e4a23946a18ac511420da63a012413340c580ee086a04ac19d1c81021604280c5062a08b404a82b90b5e0bd407889a1133a2c8498182a3041a4b3c62b5303845a0c5490c818703ee3c342a452698bde326a91ec36d078947ce0d980ad1ea9477e180831c818b16bc62985af17de026c57780c505ea03c48ef8c512472028493451df8b5e0afc03f8bef01e24dc418582f518aa26744d0809b15de29d40438c230b7e050409787e5109e4cb4618850701f611148ef813b078a08bc98d4e8f9ea20c262b3856304d903162d78bef0b5e0bd40788f330fd23a3c3eb842b018a0c246184095812a16bc9a151a788ae3a861a691ac812b4f4c2d78095010a026c57782f5062a08b490c80f11642099c8ef931d0c4230c40278ea0812b02549e94c7d885e31f204ac09505ea026c2d780f115de2fbc8d3925702ae31442f391f32605469e04d85af15de31442f382f117de1aa43af91f31199025604a93d2a34723546184095a3460b749c782f5010a026c2d780f115de025432091bb042e3e5446a923d027502562d78bef01362bbc8d1822f05ba05549c7808518ae025431293c51e6502565f7830b134203c417a81430fca452c4428c310a0e03ec04a813aa3474f4c8d3809b0b5e2fbc18591a2a71f0b5c17f85af18aa026c62991a395de0bc48c786a90dae30f427d814323461f92812c185204a01c410a5347a0ee3f1c0df8e9aa6570bd499a80ff1ffd0a068e6828080e7085c10980731f294c761338b2102e14c0e1788803119a07149c78762a603236c0b852fd8ada186a948c22d0daa1b1c51752198eae4862455c62b086a22aa91fc45709fe0d342445239886a457479951f386164d228d0ce3f00ee0842799c30b028509f618692ef04fa0502786c755268d38fe10b82110b2e22fa406c2f70da24a42349c4ff23e5021604d80850b5e0ae434940fb8a0e0bd407d4693969a2bbc5f78a7503560c3c0bd880c810b4c0c04286931e1a1e6498081ab0b5e38fc6284f0da6060c3c79985af1e193cce0428693114b1e748d345cd85d20c8a042c5cd260648e42d7808518a1173691c86930b9a16bc8d045cda60648e43bb823b0b9a4c040d588a50b5e3cca7ffcb211ffe099a91cc5af01362d34577901b18ad1a4e34985af01362d3457793a718a1484628492fc8d2716bc349925b05ea4e942ee888301362d345778c3d186213e40538ec322d348fc99546938b5e1a4a81cc31724212c86133857104d51a4e81c8c51169a2c84042c30f01362bbc62a85e703561ddc11d80f1010a1a4c61187d50fca110409e80cb1d9f040c767503998aa026c5778b4d16421ddc11d85cd24723cce6118c310a0e0bd498e8b4d0142) (q (ReplayFast.packedGroup 6 0x40476c80d3091d0e5673083951ced5196178876093ab13d427989d4a3eb04548fa537b81f21b5c9bd9306a8c71ca43a249c5a026272426089c4a60f0afc9835013898a131c4fd4feb81ce3faa723ce47032e404aa30c56f06c5516e59e8b551d8a2d2aa2cc59d0a91515e5b584c116e5515662184c11899514656e8ec515d9405e028835e8813102480b544d853e12daa22c4f509e62a320dbc1b70bb5395672983831ca942f61ce906ca13f42dc1c290bc9c93427c72481a720e550fe87b934f9cc24d3c73b542f85ee1dd264dcc9b11c94fd602f88c8a7e70c1c45353f1903a0c929f2c027003202da9c1c14f27054f8e284877484af1a3412b8da519e64f460cf8d82a76f13dc27a8a92a7670b74116933ca66b0bd499a53ad873a437a9cac60d26594d160ef9256a1ef4d14872838521ed4e0e0a981e2a6ff4d14730934f870639a29a2c391073a436299dc4f509e630b299bc4f509e62d6a999d0731c9206847e6533189ee13cc50552cd85d64e52931c56d0c413fae22f8fea849f0bdc3a8850905c6093c3ba5217887e10ec63547b1887e1ec2908c4f709e6310a8ffc4f509e62762662ccd9098233128a2c2f724e61dd288ec505081514fe298853ea10f1e8c7d0850909dd40a63e2813e94b30c3c52c4f5d8ada3d727f5c22f1fd5099676f848b04ca122205cc017002a02e2812cbf5263e313280bc56b26893f660378fc18092023a7dcc1c9028138de99787949c6701249c3425784ae4cda37cc753045a1be2717ce371f3e38cc0cc81a51c5d3e7e71b81a7033a38ba719ce33033e3eda71bce371f3e06540d08e2e9f3f40a40cb8e569c6f3f647e0819b1c6d38ee725900d202e069c71d4e4b9f3e392c0ce8e429f3f067c0cd90749ea304b413646c58d8a312a7a4c56d04d93a467488e9a9e730ba417589329d3f13dc27a8c369937214c28b4b1b8a7214b436f4aaba10e495a535d0a11d3e06fc7e64a63860a28d628b88c1a362050a452cc41098e309a416c30f24c91ec621d8a7c8e8313dc27a84f319191b162608c408d370c14932461f84d61a6c172cb2126fd0a5e4298518827b0c3c09e428b8d8a2292144c5450a661b9210cc50127c907ee92e91ff24b507e62b4861c83b7140475c8770827b450409e41c3908612f20b7c085285e05bc18c82251e9105be7cf81f902de070c14481f91f3e076c99941f99f3e076c908816f05f250bc0fc8f21182e112c64d8f3e83b73e7c0b781c303b607ec10c907d0513305c99d41fb857a50bc81e870903b63e7c3a9816f05f245bc7a481ad0f120b8c11a81fb28b6026c01589a112c60ad49db41fb835a4f8c448874083b73e7c0e1816f05f250bc3a98225035a0b8c11a81db043207ec92e925b0c26516437241fba85e0be411281ad05121d4c17181fb0516305c00686250f610a263a98201052e003210cd44717ad07eea17902f03f63f740ea8f5121a2433432a945683f70be40cb81991cb6433409385c907764d3c90b41dba85e05bc1128709207a08040fd81db0252046c15341fb857a0894a17903d040240e4271870920821d4c0b782f9035a0b8c11a916f054e07ec08d83330a6651143a141c398a24ea45ea416f85120bf41728b1b044e50bc0e1882d11820b0410c82fd044e0b940e188c10c3e04d40968a351dbe05bc90a90ed02da498c29683c3002a46aa51ac2270eba39447ea8f15034a4eb40f248c1a422089c83e482d85120bf4a2a82bd05120bf4a2a942f05120b44384903d054607f4a2e41c394ea298c5298aab060a1d3419181c310551e260888185054d0a26113828911824844a1f8227051250bc535875322de2c6c10c8f391f721e243c884db11824844094813b01424fc418293f327ea0b9c9c14789a85e191432182270ea61bac3c493b30dfe1cd4416861f0136141c51a4fb99e7250bc10c8227051229ac3a9878f24821bac38286ff0e6a136c416933d26c628d611388c1025204b409d86e9289628d490f93309e73089c1449333118129ae4609211017e4f449ec812d259a43b479c48c194ea298c5298a6b060a0abc88e8f32851350bc8a28f9f0ea640949b788c1289a0a247dc544d844e5134a1748c1a85e1d4c11388c1001a5144a265025844e3c54113942f1f3e3d24812820f289940963a9800d28a2084c16e81b3204a02ea8a2c2bd285e1c24820903d26de4514a2e545f856a5102a2ec2271e29451610782a70222046c7ca813a9f3f29d4a278a62963731445538bd516360c1415a914524d507e63a980bf052a07e42558f9f0f1d516e2b085690e81507625586a2805b00b4a0e53b38a124ecaa2cc0f303b53df675f8f7d0829515e790829521a55156629945395b6452297ac50325e9514610482968f63336c6298ce10f623272497d413017920b649789a112f628444b1830502120bb4416544f85ce45220edc2f90a12076c92d5269a42229ac53182af14e94266281848a8c3f187c934844b19364262a26d021289a41f4096875d1ca23d440cf90a8a89b06540ce8fd51ea242a2a25c12d0d19512600b801501754d9e0b980210a6208e279cd3d11e714ab69b392ac9ea3159c7a846a1a2ca1a842775447856a314a945d0610ae24a2aa22c48b0dcd510e30986cd0edd51060ac8fc6a87f0b0483e46a38d4608e2a1ec22b050b0c2c142543b82b229d2a1cc5010911) (ReplayFast.packedGroup 6 0x2fd43878709189a318c32383670c5643e2200c4c7098a310c62693070e1e2e941588bf48433159439a872d0e622ffca438c4283cb09147b3415b8e621cb439a85bd0ace1594070815d02b651fc1428bff04320ad4159819503ca011c7cd904f20c5079607085650e6a1cb43988309172a1c3c5e984c321d2445c23b8f70837f159c39a872d26d1056e398872d0e6a159c2b280e102b6152c0f287310e5a1cd42de80e102ba056c14285650ace152c0df8fef0802011c7cd9481209e0e040ca90ba8803159c2b28fef0612123c5e482b51eca42ea142c5bd080106fe80090e9222e43240218241037d0796a399479073638e472d8e8b00860ad40dfc51d1f0a059a0adc5b90ace1cc40dd81e5050a089c0708a650aca15842b385bd0a961cd4396873102b64284841907729060e040ca8e4d211a4064a3d83b282b7056c0ac85e9037e17dc2688527210a0e4c8534527a136149c84045f7a4c206847228e4f0a4f0d2c3dc851c89a3149c1a584d1107a428c45b851c8a4f41b474e8195008a3e6c80744d187020d2c41e88b70a3a424446e8ea2850b089c7ea42199fce402c237900083cb15942dc872d0e623e7485390b108de42120bed07908de41b20aec5610e62496a070c5610b7a1cc4070815d24b630a20aec0e114ca15942b085bd0e5a1cc40ae8a890432510c9c88a7f149a05f453e415d8e621cb439a85bd0ace15842b28a6501c2079415a8fdd0e621cb439a854b0b7a159c2dc85610aca299407081e5050a0ad4864815d0aca1cd4396873121aa134485d4285856a432486a90bb21a23f74550804302b20d2441d883d114222dc35c85270bee0f6421c844f20d1079692b8bb30432510c9c88bab159a2ea40bec5e9223d038653285650ac216e42b385bd0a961cd4396858d0e62495c142898901c2297c63d82b3171903864c487310b1a1cb439a85bd0ace16e42b0856514ca495c14282eb0a961bac0f282b502fa42ec86a90d11fba0c1c19586ad0bca177c0a3831f01c220a441b913922aa189c3bf41e594d20abc85d90d11fba17942f392c482fb262453287310b1a1cb439a85bd0ace16e42b0856524ae0a142a582b5217643548688fdd06561ab42f285df028e038441b915503ca40bc0be898b092a2fe20f2c1e51e41262e0cb85891cb60ecc86049898e122994398858d0e5a1cd42de85670b7215842b29257050a1bac4c48c85176926262de87090e62163439687350ace16e42b0856514ca495c14286eb190a4ea45454285972e0a14384852f0a96262461588db0c5640241209122931330ac4c58989217643548688fdd0d5a17942ef80e1106e4554313864721a50a165388b970dd62f9c158822b2192434455085e5183e307427f848908ae0a146104c7ba17643447ee85e50bce010c9404bff954243225fccbf90e1e1c2463d4bf997f21c1c5ff4c85860e44ac9664bafa79a418a5c9d0fb10da487c7d8827720c5299639687350ace495c5324aa1a5f2435253bc7350e6216f42b290b894cb1cb42b2919d0b7229dc5328ba10e621cd42de85670aca2f145508b9325f243225c9cbc5175e0acc5c9870f179e130c874900128ea11dc0ca8e811ee2418c0238f9a954316e42de8a77175e29945d087310e5a2a841598b930e1e42fc5e74aa18b7216f453b8aa1175d29de398872d0e6a16f42dc85610aca496c6428a77150a309415a919d18e21ad486a4c9b993647da53bccdd14ed42e6864858d271a42ea729c5650ace40047f38fef07360ecc71c4cdd8aca1cb48ce4aa18aca1cd43968e5294ef1cc439687350b7215842b2925b190a337453b8a990d6a2a8453682af1ca742e4398873521920e041cd948895431c3c85f8aa099bb1cc439687350b7a16e42b0856524b632142c68cdd291630fc35a8e5305622fc43878c49217f130c88b4e53a1920e041cd90bf0fc2394aa45c7310e5a1cd42dc85610aca16f492d8c8519ba163415a90c9271b0e041cd938ca9131cb439a85bd0b1a42fc3f08e58a71b396c3f090c099bb337461f82b52175337635a90e92172130c15a82b118921c3c5f84c858aca16e42de872d271a32148ce8cbe990b33746424e539ca611bc72c4cdd898e33729c6c7310e5a1cd42dc8c5b1562159c86482b505662f7c60c826d045a4e340938ab1044e4cca7b2c381217e3d942379488a09f413c1c0903ea91309145e441338a2e04cc977547fa8f251cc2378e8b2016068486a5473a8fe39921bcc3791c72065472d4379a7ae39941bc83811cdd447ea39911ea90f049c247548383423f42835c043032a520c83587f508de52168f2834aa907059c0ca824120d552067f7904f032a4302798c04308de0904798547f9fce068485d547d801e438c8879069008611bc798cf31069541a6007910f0482430a803d0d1200e0654834547b8e1e487a268c46f09a151e68649477a00206847405475a00206848645187a30e0d2aa39d11308de43baa38cf850a393fbe7f783811fcd51be9fe8324a8db08b415c8fbaa85f1b44a17478f86321e3aa35c5b7077951a62ff81b8a8cf184436c877490bf47a435a885ea7ab0aec9ea53af81f24eba921c50324854c6636b9318a8870beca214ce3836a338a8a6c3112299118617a928c846f08dc23052f3806e003a8d4c50925e5456e189915a9db313dc8d441018e1e12da069c6d70b5e)))) (q (q (ReplayFast.packedGroup 6 0x1fdc38084a9095e1af20afc0cf23b60d7c27f858d0b8a02a439a872d0e620a3433d90f5221e0864436820302b64e1482e92f3001e066c2244063819e476c1af84ff0b1a1714054872d0e623a2c737820310da3904716806304ee06fc146815f0cde0864744815b0b0638e41208195056e3b5c0c041bf8e6239420b3c16102ce0e1c1c78e75051a39420b3c1611d020e2c0b3416182c23a041c290e882c30e041c78e648007033c2c68731000605840bb8ee5214e06e61c0908482ef05dc874837f221105de1b283870509058600180cf0b1a1cc40b090dd21f60e4c1428ee5212905862c6837d0fc1000e1be80030e620d149c38f34828f23cc47a82af11dd042e0ca902080070df406780a90e6a1cb439881611dfe05dc1c3910f028e000c007815b2139000e77f810b1f360ddc0358faf270a126c0014177819e3bfc3989109037e429a0b0c37d019e1634398816102ee44240dc81bfa442105c88a41b98e62058485341779dca429a0b3d0a7051a44220b0c37d019e0d7c8ed858d0b8a1cd43968731070e04847cd837700460584941866d07e2049c27f8373229e138c27584590d4206e416e82d905421e4c394416189fe427433d812723a9042e0ca8f9b20b9000e0328dfd056e206c40c87f122ae1484249810b20ba000c7f48177001d051e11d817320d102a606787350b1a1cc486480a9028e058472d8f1121820e1c8618ee520f905862c683a102cd051e39a873102c2396c0a387310e6a02a40b08e5b1e22430406790c90e5a43541dc81bf066616342e2829d00da088214eceb30b12160481790d302a24f3498b8fbc844340bc2c48eb282c302a439887350b1a058475480c302cd05863988735219205847d282212182126c39690d520fa3c84431902f02ba211c7b087fb02623daa110c7310e6a02a42c683ab04e23c8210cc0cf0b1a104482987f707a21c047c641bf88c611cc8ed80551ed5058605487350e6216340b08167a1860a3483e41619e4201c47ca80c31d51056e0e98ede81531cd439880a920f9038624d84cc81531cc439a90bb21921cb486a815b1cb6481c42087cf007203840b090c301523e9402e808901863c847548863205e065c7ee816583a6458a054c7310e6a0584861815b019e059405483be82cb163443690c10b8a19bc20b90d282c3033c2c686870b8a1cc439a90bb21921cb486a815b1cb6481c41e8f6101c22a8406783af2182133472d80610d0e481c41e88b7106e455c2ad8dc30b1a125424d8fa5053e40bc2c481611fba0594029817302e208ec130825103961afc1718697053a1ca418c905b1e410596343844b286605c479080171ebd05860cb8f8902fe06ec0f6822082b70384398872d0e6a432455090bb21aa033c2c6907d02b63b94861415b82b613342ad886723220d0c8e883e107c6010c8688ea9256a3f720aec5891f0d056e24a83b32182126c0a3c1211f49038639a8731217643242c6837d2719033e39a87310aca03840ad815d019e43041c090ba819f05740df816702b6051c06780e114ca15942dc85670a961cb42c687311fde089411381ed037605841c080431e4605948804161a1ba43c412081610fde1fcc8ab83fb211e0adc10c903e850b438c1c090f4843309cc9e641bf82b6051c07085650ac21cc414281be82cf056c07085650ac21cc40ae8167037f43bc1c090fe82cf05740ad80cf01c229942b285670a961cd439687311fde42141c08043218244040bb816582ca11bc3fa85e5290905762c681470b7a1f820adc147050a056c39890fa82b71cc439a90c90e621cb488b87310ace16e406781470b1a1594874815b0fde455c8539001008608940f68449211e09cc5d7415b8e621cb439a85670aca033c874815b2002010c83e81772145056e39885670b72159406790e9044e06ec7919000828f1594398814721d21cc40a38e810e621cd42de80e1028e432406785670e5a00e41c29001222e11241398b92828f033c0708a650aca15842b385bd0a961cd43968731028e056c0ae8e8b1c72396c0b2c04308de0904a38817682bb1cc439687350a9616f42b3856514ca03840678561028e39940adc38f07363f9c87890bb006e09040b284490fde1fcc1399157116e1aec29190dd10da487c81f8ffb1f4d051e0a38e87073643ba0a3c147071e0e6c85d90dd21e23f9c43680371f4e11241398277243e40fa0a3c5e70bca38e47458e6508de3c8c0219186819f03842b285670b7a1cd42c6873102ba033ca39947907360e041bc8e390e1e06549eb8e6f00f622fa067c7310e5a15842b2815b019e43a4195815d14ca159c2a5858d2002445c8898147032a010c12085e50bbe179c853906302ce119c9e687ef0fea445438791e507660d2c87d86ab0b024552067c15d0aca159c39880cf1fce0654842903f10c63c9a067c15b14ca06fc2f385e502ba03842b285670a961cd4396858d0e620e4c1c0947d04321c3c9e6948120d6033c77642198702152c1d98e531e6244020dfc0e10aca15842b387350b1a1cc48779007070201b445f90ff0e1e0eca0aeca7701c1056e07087350e6206fc0ad80871cb5056e0df815b02ba03842b3873128ee100462a41bf82ba056c10c80e10aca1cb42689487037e310c5d284c3056231343878bf489a316e4142815d02b608640708a650a5e16340df8ba50562) (q (ReplayFast.packedGroup 6 0x2ffe2d4883e9757176435dc6bb1b420e1c6d146bb8a52367a2ecc5d90d7614a4451c0691a6d176635d823b00d601b4451838d0bb236346b78277033a018a2ecc52906fa138427585850bb23dcc25692a491471aec03488a31a760df4343844c91471aec0348d308fe70e046ff46bb80920df404745a38b461aec6f0837f1be11aee1c983811bbd168e6e38dcb070e373a294c37d0b463f6429446b994e236922d4c4ed09c24ae40ad84108b47168c53886bb1ba2139c19a814f09c21d5c27685731ea6384c63d8d8f06fa3dcc41f8ee90b521ae470845a9847609742d446b9847613ac354837304b616a645e8db88b471aec1be83a3074a168c2d485a5034e067c35c91b91b0d1ae619a83650eae13b427384e1029e015c76f85731dd2149c41f8f73037631ec7a9823b0b2a0f6423187f31b0a365c6c99061245236544518699256d16a66e785270b2a380c29385750ae62eac2d486b90ca62ffc95c8e00975720fc1ec8edf0376225444f8bab1c0f173c32a85f497572eac5d7cdf5257236825d5d2bf1c012ea66e986bd1b39168e35d833506ca0df43ab84ed09ce13840a7854b0b46153463d8f530fe6373c16d82df1dd23dcc5d4825d0dae0a8c6db8e070b4309e453745298d7629c41be8d0119ee3b7c774883f1ee614a42d1854d0a9e16846818d070c1e1b5c557452994e234045d78bab0a521aec67b85270b2a34140a7857318f633c41be8f7308c615d4774823b1dbe29c468082e105aa4afc40f8e5303ce228c44f86c1116e22542d4819d0d7e33d412e8d069757053c35d8cf70ae631ec67881490a4e165468284e7066a13843ab84ed1ea634242ba8ee904760df402b8a711a022eac67d92bf1ca6340c45188a10b9e0fec43986991a0e418467a819d04f20ada729c5270b2a341441f83d91dbe06ec2b98a711a020b8416a92bf103e079c68186c124511aee35d839d06fa0e647ec8cfe9c9b1a2468546bb94e21aec680837d1fb129c60a7856714e1391633a864686f719c46f6405d80ba0dea720cdab0b62368c92c88949c6f1d5c3a986530caa191c6d44e2d8072208266ec56d1b4d31ee3ab8755066a51622f8c89f262217c2610c6470ce2342a5ffc7570ea2369c9638da097f319646d44bb58bc20d0a5d9c7550ea6483a5d8c38318cd2ebe67d8bab873e33fa5d4c54d0a9e38646fc92bf1bd1206e2be805f103636725cbd17707652e56845837497271ccc70a4acd9bfe34ec6ab803520ce4fda075c7550ea61c7c390849504e62b32038c4951bfe3d6401c8033006a34ec6e88d1f1aae01c407547a18f4238525c6cbb1184d2b36768815c95431cc46854a778d06342a538c7570eaa0cd49f44a6587b2262e02781d31f511af634086bc93131d5c27684e709c237646e383351ea523be01988c491bb1534462486d806600d468747ff9b2200c4700805f074a2322075c1d301d51ee6293857306661d5c27684e709c2053c7a985950f72388432a80308f73149c2ca833b0ffe385c6c9854d00be09641d287b88fff15cc19d86550cb21fcc6fa92371fc21ffc690908b006638041d2816282ff0e4402f88931136455c845817f03da34cc0388fab1e863452241c5750ea6194c35e8dbb0caa196c6de8db523b2224c8ab848302fd0f6e3a983da9037206c2a885ac9037226c845837a903300cc2a6927e8ff70fa479647f58d121e823f9cd8b1b0e362495f8d908fe3364c3f7c6731b311af63ab87510d791f863ab875325951ee66f08dcf1c061654293477f871a33fa360c7570ea2194c32a8d030d7b075497e437b873a0dea35dc39b1bfd1ae62a686550b511a861d28de08cdb37fc1c88cfe8c4f37b46ee83851a1517de2fb8cff1bc20e146e745f78bee33dc1c78dc68bef0e041cd8cf88bb336dc1c68db28b0b16141c1838d1b9d16166f083991b8d160e0908d708b0336cc0338d848aab362c0338dde8a5f16546d445278eae1d540a783330ae61522290c55508de0f841a144d18af615f46c444af8aa2153c6eb44a980da3f02249c4390bca3b62224c551070640da200c4990b0a1bf2128c25120fd0ece2be85ac86f31cb4815434b848647ea18ec25b0dd10b2e2be85d8827b0c14173831d027a20a214ec3111d8618d43f593a2851b18b414c42858886080a110c305114d086617885e71db1080e27b8a34837f0c5471b41b98866298a0b3c25d0d810586759849b0a46133435f88b510cd02a60b081671cdd018e779889c80071cc400180a900aa012c39a80150b1a0df40dc828d00c6394484a838f214d06e61be82cb02ef05dc0dc90fb071644220dcc38f074243d20bbce811cea0e1c73740cfa7ae066c0ca8e388153000c00a858d06fa1cc405487d102ee43d486e839321f502a600180cf0b1a0df42e28687002a1cc403180a882bf11cc53040a9a14e06e484a40638b1a1f42001c0cf0b1a0df42e287310006018c054868702be42141cd90a682cf43741cd90fa82bf033c2c685c50d0e06fa054c0a91cca3a041c98e74815302a41d0839b21c502a687483972211018e398858d0e5a033c054800302ce0df42e291db06be13fc0318e81222e43ec101886d20c63ec40cd82770442057c2128219214e056c80080370891088633d90a680c70df4398858d0006059c03183a102bf057c06791db06be13fc398909d07e24254067858d20a6) (ReplayFast.packedGroup 6 0x3ab42b886a1095a13242bd92ff0aa21f7c238883723223cac44a85a70a3614a43958dc28a530d943ab875509ce1d4c27584b71b8212648f889fb196616047bf862b1b79146e1c1800b1ade01240008ead0ae21a847fc823b099215442bd87df232222542d38653106e3cac5ab847102e213b427084010a3636b435e81d30826112a28dc19d1cde1cac6cc44c99ba2355c23881211ae2126c759851b2159100624c917d0f6900066b7800b070600046e88e110b06156c24d90ad024e355a0ecc55b070604ac6ab8fe3107a3d840928d7109363a52000cd6f070615ec25780011bae10045ab8d77024a00046b783830af612bc6eb840116ae35dc6df819d1b2a36ac14f86bd08ce38640ec8e1e88030e0c42288492322226c7f18d5d025636fc0ce8d951b561af42338e190ff2387a000cd6f09d61384244836509ce132400084010206126c25c85290bea1ccc1c1857b1ade2d5c422919102561fca294cd6f070615ec5ab8849113613ac1b284e7020612e43aa82db0ea60b7c15087290b2614a40ce8dbd1b361fe435e8dba8a53361c2378eb28803000426484af08020484266cd63033a359a200c57b1ade0e0c3ab8753099a0494732812b1a8e1f7c8c888950b4e1fe432991751ae9000626484af1ade0e0c200800108de37646b481251755000626484011ade002c29485f7000213360928d68800312641c184cd10ce21948c88f2b23a200048f845f7824a35e2294c4e706ca13ac25b84e109121d142fb8caf033a12646cb44cd87061332200c4e706ca35bc27584b7095e15ec270848900160e0c24d8b57108e212443c889b0b4e194c200846f195e31b439f44019bb2361c34c827f080113266b784af0af613ac2708489070613242948b57108e21e43bf846f08e637646a78699080209cc13d93cd1b6214b42ae477f87063aca294cd6f09d6138424484af09920e0c29481251af235a423784991e261ed22fac75119ae32bc35a846f08e62f4412d8d4e8a5313ac2708489095e132400587450bea14a22fbc4e706ca13ac25b8dc10bee36c2294c5291b5917d60058d6f0e8a139c1b284eb096e138424486bd08ce1dfc0ec8e210bee37520ecc4af00920e0c16a82df0ff219542e78895113e34ac08e826b02e605b429681bb03a607642fa8d0d07d234d2695c2db05be0a9469581ff215d13262bd8d6f0706166c14f84c916ae35940ec8d2a899313ac1b284e71ade0a7c25c86eb0af610941c187510ea6211c4248f611136169c7378e87175211bc2644e878af61954759846f1baa3a062338d9c9cdf0a7c7328d650caa119c6ba44c9893632cc2648cb109ee04ca732cd650d7a35ca486c90d26222a62729c67506792a2e8ab87570eaa1d4c47c8a8b0a92166c2c98d871baa18d4847462d89da139c27084eb0d7a18b252dca5b0b55297e5448a7f0d6a297a712c12b1aa935be6b78da30d12382a316ce011dba18b26b7ce0b18db1d443a987a497630a8c0cd8f289757361c6d88aa180ce0962536cd8f0dd60b6c16f8db90546066c13c8a6c94ef074c209433d8eae1d4c100833c8c4f189c6814a5b9a16067c6cc47f39c4a37745d88d608abb014c2ae45a39b76069c68141619c1a1af46d240d3833e3652005c00b0ace168c0b080d30d4214a627584e10912139c1b286eb096e36746d185f71b55034e273836509d61bac25b85670eae1d54270814f0b6e15247c6802b003a175c0698d9d1b4612644fd847108de352c7568daa82c3168c00585290ace0e0c3ab875509c2053c3f985b70a923e34015801d0bae034c6ce823b00fe36b4396873502c20a7c6d18dab27ba4a1a0b0cda31b5635942ad846f02c11fce2d18d9d09d613842b386a10912168c3ab8755029e36b42c685491b4636ac2378a068eff13ac270848909ce0d9425b8e191ba638042fb80308d77066c91b46a18eaa1d4475692ff0dbd19b61c18dd51c06385c71080390aae0a6c422919123a23f8c70f8ead1ab5168e0b285a28c5b0fa497445d99bba382c9098e248b471a1c225400b8a521a8433685670b4601fc1c182e105b61d4c2ec85c90016084c31693dd0e7a36ba316ca8b150a18b452d46a18ace168c6d4866d8d0e059422745298cda0eec2948679089919b629486278d7a33ca294c6270a52340a313c3bb089a1a1c2ecc6831b5d14a62b3836509ce13842758cf70aae29dc2948d070bb2170c2c6848919fe12dc68485f788de126465745d98bb22a8468445d99a0e33dc2b3836507061d5c3aa84e709c213ac0a786eb091233fc25b846f093231b44fd85858b6e1522294ccf70ace0e0c3aa87511d5a33b497f8cff0dbe1cb4684849921590e0e1be85290706161441f85f68b47162c8114165881613b427086bd02ca104a2c2c3830a520df42c28f730bed102e27684e1081a4ad420545858b46161402980f90bad168e2c2837d0bb217242d1916303a6189c77f86ba8c4f16141be85d90b92168c95a83830a5213b4270840b0d06189a2d1c4ed09c2168c76f840d0cf2104a2ecc3830a52176477485f68bb3138427592ea8b470b8427682d509c2183c208868703cd16162c283830a5234046f1838f0cd916161c185290b0a0e4435045858efe33e21c1c5290092168c2eb8ee9070616146f143838a52168c77480490bae17641c187f28bb316146e845a38a520df42ec8bab0b46))) (q (ReplayFast.packedGroup 6 0x23e42a4401189da139c27084eb0af607ac00885539c024ad497443418016036497f800106ca0e0c1a0859f077a29fc23884771c090d0600580d925fe000420583650706154c264847714fe240c1de83410eae1d543a8814f256a15b468f85490b6a18622a9c0d905aa13849a640dd8ea63834154803080171384275800b1d5a122406e451b8af6196c76944c99c324ad469244af8eae1d440ec861881d723fc075449794fe11bc6f8433f8bc244ca06ec0dd00160004205833f1bea3ab46fc836507061d446f8846f14fe2a745468a9b077a17942df8a9887f700fc3fd433f9d5a37e42ad83830eae1d4495a856d0c32346c329803f03b237cc2bd85ab112a46448e88df083b319dc6fe40dd801607641f083e3067e03721a0c5670682348219fc0530ace0cfc95a83419dba369a19fcd212556344a06ec3e307c20e0c15b8a7f067e0d0409383fb1a3e037422443fba56a38344628d02856f00041b283bc83b3000420588ff070629f41b287570eaa053c1de856701d715242db8a908017000420583650706354c0708a7d25fe002c5468d55077e11bc2568d5c81c30f841f180c19ab24ad4687400b9aaa3534000836507060b543a882df029e4bfc00585710ace2c846ae83bd14bd002e1b287570eaa139c275800b096e357c24c890715022a8c032d46b0a91002e00592ff06ca1d5c3aa84e709d6019425c829f1a9203040ae8d571092226c81d40c18eae1d542c6854901d6240c396846f1ab901964838a810a9216341de400b892a354c3ab87550ea6105c6ad85930a921c7c32388f90b7e4152000c3830eaa1d446b78001018215ec07085711d5a034c97f86e70476097400585511dee07ac44c8d4d07f601946af872b1ac101961b2832d0eae1d54273875309d61bac24c8aa1096e241c55289051a923dfc6ad86310c561bd415b400b81c215c43aa87511ade3ab497f86e704ba03042bd800106ca0e0c3ab84e709d6053c6a78db1001612e46b4806509362d5c2a98907108e361c2a4904d0b36416413d8dd8801703842b88d6f1d5a053c1c1800b0002353c0908365078633dc03092090f8e3cac545829b1bb10386060857b000235bc005836507061d5427087510ea613ac0a78489095e07646eb85ad1126226479583fb16ae35a407084731a9e04741e18cf714be0a6c1b5823b04b6376424a8db115160adc2968eb081c3375c27584e109120e0c16a82df14fe0f0c08e8d4f024a03846d841d99ade13ac2708489018215ec000800b06ca0e0c96881d9092e29fc1e1812b0992223c44981eb1e562d5c0928d46899315ec6ae87df106e3cac5ab81251aed125e23784711a0e04ac6ae41d9818200046b792d10af60e0c0ec846f08e2341c6ae811d1dee35dc4498f2b16ad076606084af1ade13ac27084890af60004005836507060b543a882df14fe240454e83c30092076408e826b02e629842b6849703d6357224bc57b065a223c3568895112607ac8aa9191176a35620ecc753153e1d4454e857b06ca1d2c27384eb09722a5c24c849b092e35dc6bf889523220d0c27e83cb1046237c8fb8a72818300046b7800b06ca0e0c27384e109d6374406084891c2211bc53f83c303b2132408e84b91ae2126c54b44c99b72384416a82df1aae0386135824314c103060058dd1000235bc1b283831d5a4bfc6ab847114fe13241e140019ade002c1c187550ea200040608dd11a02018407085711d5a4bfc6ab86e708e2097409787b51b72384c0cd829f1b1d038600580c11ba2000468080391ade0d941e1838309c213ac2448e1108de481c6398837107a21047958f610f9e0a6c0708e131ae20a7c6c78163172636e2069c5710d4103062bd80011ade0e0c0608cf7033e361c6ce8e530d7a37546e987f911263cac14d8b571bb20a7c6b440c1818215ec0058d6f06ca00041e187550ea2146c06985838ae23ab4294c25d25fe1b9a069cd6f000215ec06985dd0d7a189c3a887531b56415c32987a51b5d034e6b784eb09c21224005800106ca0f0c2bd80c10a360cb41c180d31b56369c3a8846f18e6270c63a8cf30aa2415c9038daf0bbe20dc39991550d3236b2069cd6f09d61384244857b00160d9400083c307061d4c0698e191a0611bc0cf905718ee3644729862b1c2d034e6b784eb09c21224005800106ca0f0c2bd80c10a3614a42c180d31a0d160e1c184ed09c21d442378c750b06179c2f28af914ee31922c1c46f20ae160a294cd6f09d61384244800b06ca0f0c1c18e530a52341468386c108de160e7268c708a5313ac2708489070614a470f87f9112a464440c8d251ffa3502294c57b0706415c23786530caa31cc19e8e230e6619b228dd3df19ea1af40cf85a31b0a146c6df90570ca6195419e8dbc8a370e0c27684e10ae23ab476e92ff1a9a104c28d8d14818315ec0058d6f06ca00041e1838309da138415681a7033a4f7c67b8cf10c4e1af406085711d5a3b7497f8ced082633a428dc47107d23192060ccf7055a0d941e184e109d61224683846f1d6631cc677829f0e8900066b7800b0706012400085711d5a12b40b884c90182154428d8d4d033a35246a586bd08ce074c6ac8d5b1a1e1fe401f903481830e0c0058d6f00023ab425684c90af636c45d4819d1b0e36742338dd50ff2224c7958b571ad234d40ff80c08a370e0c0058d6f0002) (q (ReplayFast.packedGroup 6 0x362c6d087f9089237da19ec55107f6464444a83e91bf213843a884eb1aa6124423b8aff191a179c2d3421183aa3682075c1bb0022000403280bd1be615441c18df5042237dc2e7865501d6346c1f482b7a31a0fea075c065000203aa108c06500020844154c0eb1a3508460328001017a37cc005875705c20b543a980a103ce11246c5819f033a33ec0968db481a715441c187570ea615c46d081d51dba37d468d83e907f620ec450815d0376381c6fb84491b16067c0ce80d282bb15c40b88607009236d40d38cfa81a733ec2568db4817b0004032840b0ace12bc2b38065002200041b283830eae1d540a78df5017a15242c685911bf615540698d1b22c603ae0e98da081a7155c1fd88371e5647c46f840bd80ca00046fa80bd1bee173c00885570ace102c1c18753003a3f940dd80d31dba346c1f483fb13ee20ec315935481a7019406940bd80ca000405e866b1bf902f63ab858b0ea6191a032c7570ea602f4032858b0c8e19bc3358dae80cb02f4008806507c20f8c075815d256a1994694415d82ba004403283e11b4d0576008806507c20f8c000840b03aa34844c58d3c81d7000420587530682383469080eb11b63b72075c0eb02b9019605e8065042236943a98d3b040e1932108c0650002102c1b28383092e02f40328211067a0004205834100160d9432d8d91033e340c15b8d3c842300042058065068202f41b2838305c20b543a9815d01d602840f3821100924c02108cda70782196c634415d8eae0b8416d87530c8e19342cb821080cb02f4000840b00ca057495a81d51a3e03ac686415d817a05743398da5017a057433980651a6203ae0fe8d131b06013c005800106ca067c0758cf282bb019405e800b0002102c1b287570ea61a542248e1502ba262c688819f056e33a20aecd2f033e0674675812d1a65019632980bd002200040ae80650d2a38543a98757017a11240088d2d2322225415444498402165c32842a9802215442bd800106ca0e0c6a282b714b5019632983830ce601946d2415d817a19940ae40658af601920aec001081607546d740bd8002102c20b80bd1c2e07546d440bd82ba105c00883830aae0f8405e8d0500723cb48c88895055236a43428e228553383c2bd8ec8817b17740ae841709da139c27084eb017a47b42248e0e817b1d5c170875505aa053c2b390931a7e3b9c0f3821d017a16d4719415d882e0004008840b0a36383c6d485670682385c2ab83831dba348c1fd88371e5605740618d0482bb13b427384e109d647b402485d70ace0e0c16a875305be218c6c9858900ce057424a8e0323e23e2c7108d751f1e0aa46c0451b8022105c000840b0682385c1f083650706167c32d8497877a31a2224c59f00020d9415b43db9b4e074c11343418eae1d44a0a41d987c6344a032c55125410046000840b0eae1d440088dd10ace01946e986190cee3772032c0111ba200046e587570ea60194329865725123752032c0011b9601942ee80111ba2159c0008dcb08161d5c170875505aa053c2c58549003a05c40ec8d1703ce0f9433789e883b300446e8856703b107563ab87510ada075431042b7809203ae03492b0802300046e5800b082e375469a81fd1b0e06740cf8db1025a33da005c00b056e353c00881311a2d004600580111ba20adc6a780530002372c2058d9d2556374c1f2865b151e377433980648023002c000840b0eae1d442b380111ba603ac30c42b78002002c20587570ea20adc6e9856d0c4207546ce42b781b200040058dcb08160e0c3ab87550ea21d4c0a785dd002237442bd854d0cb616ac44982b711f22a2453e8a850bde0f945268d1703a61a3c1ed8a8b1efe37641a08d8687b70e0c270875109d615c40b5849114be375a15bc011056d0d067959157065a052444e815d0de21bdc8aa8ab70bc22a52008c00b00020e0c0a785670022372c3ab875511f215242c580648023159c000800b1b961d5c3aa814f01d6004432b8dd50b160f6c2a441d99dba3672075cdcb1bba19ac032c4171ba9004600889110b0a2aba008c5bf0b6a245c2a4400b8002102c1c187570eaa053c00880650ace002c1f080eb14f9002e03285670022002c06c800108160e0c0a781d925fe1d543a886df0dce1cb411d8df11bf611c420041d981b21d5c3aa84e10ea213ac2488df9092e11dc0758a9d120617942a485b515310196008800b00820364000840b070613843a884eb00ca15c424881d90af60d046fc8477153a2a342f28ee2868320848bb851a83b337cc70883e108ee2a32032c0110aae002c020800108160cb41c187570eaa1d443a9814f00ca07646f983e1152623fc47d8a951e5a2a3c2ef8549106e195c2ba91571c1e45547bf85931b1e384c377889c83b301940088001081607641f0865b151d0766008855700020e0c0698edd1a360fec8c888950891034e0008da080cb00442ab800b008200041c1865300ca15ec2d58ee3112a11c48c888211be1019632980110aae002c020800108160d941c18df31c2a0f8453e8f2d078220ec02488a102e206ec9148e0f0ce63692008c00b0002102c1c187570ea200446fa856d0c32194c0ec8df30af63b8c2388df08023002c06c800108160d941c187570eaa053c97f83410ae2034c00885f508e229fc48180648beb1d5c3aa87511c0237fc30c85b30b7e) (ReplayFast.packedGroup 6 0x34e3ab87530b2a1944323816303da194c06993d10706360c02f82ca829b02f4008814d02c636f40d383350ea21d4c0ae86530f4a388a0aece0307061d5c3aa814f02ba15c475685491ab615d43ec41638eae1d4c2ca8e4482bb380c70f8f4d240d053619a80bd002200241c187570eaa053c0a685750a9215c42cf807f27be00e471b8e40829b167c03f93df00120e0c0a69191112a47620a6c3350eae1d540a78da91b46165490385490ae236aa05ec011001215342cf83830caa15dc0a6815d02d607ac6ce8cf31b364f7c01c82010b56464444d908b1b46415c3ef8163017a36aa0f5c01102d605740a68577001219540f5820123220844004854d00020e0c0a782a9034e16ac449889b22ae422c18e8dd70ae231ec4c486bb1b0d0c762a6838300720fec960831d1c0a15c4316431d870600e496083d90fbe058c05e8d251316350205ec14f0ae23ab405e42a99b6236dc6df87df1d5a3532108c011001205ac32a8577029a07ac10091910b9e0e0c1088db1240e36da108c6a90a9a167c3a881a704222ac455986890e91084635484eb09c212248c885d90d12243c48642018aee19542a683831e9507ae004854d07063d2c67b80090a9a0e0c27084eb232222d41fd8ce903a63b74374857119fe08ec683846f0a3a12241a185ef1a161a24584416b82ba05342bb80090caa15341c1816b112a224c8c8915703d6096c069820119ee341c1fd8c6719d233b40e9831c8403002431291910552096c2bb854d0706084419e8149033e017c75f818104e6080219ecd871a5e0fec03a8fab1a210aa62a6838305c20b6c0f6821b1d7e361c1fd80391a22299496042118a9a365410881ed1d7d096e3aa87510b0508466eb8d4107f601d47d58d24840307b48c885770caa173c354820117661ccc2ec42018d5246442a6859f04021a649258915121e1a2439f42019bb2350c1fd80751f56349a0f5c38319e6034c6c1819f103505ae004854d0706169a0b0c4851b0505760a68577001219542a680010706371c6cf8cf902ba3bec1c183fb1a32074c0b386e91bd2096c6338d5082bb15dc32a854d07060b5416f8db3034e3b4c44a919107f634640e9938f0dd1053600486550a9a00041c184e109d601746e38d9f1bc21fe444a9191116a0fec3ef8d191aa2074c75686e904ca37a411d846f0a3a0d0c2f78b090d1237b20a5d191112a1fe2075c049270e34da069c4e709d6167490f807b051e0a4495440bd98f63522032c0011b8e0e0c2568de918ce04ac6a84009800200246f286bd1b3d00fe9448de6801329c40b083350eae1d543a9814f001216542a486470ada19c470e4009807e1af46e98e170aee017468180390012374c1c18e010062386475681eb1ab100c68e891771ded002635e805d1a0600e41c187570eaa053c2d1819f1b22167490f8009251609cc1488d731c3200c4700849d1fad00fe0a7803f00ca337463d40659b06067c313805d87623f6201fcd9d007e15441c18da90aee16b201fc383112a46446d392b51a2600fc96083d9068219f46d74011881600441088df4802300446e580011bbe29c46f98551070601746fb815d0ff1017605e8db50002377c5388df30022372c2a883830eae1d4c2ca80eb00ba194c3248da103a6080468d8d8b172e0fea02ec011029e1d543ab80011bbe0cd42ca854902d629c46f980bd1b6a03ac0328df91b960e0c2d88895113646448458c671aa6034c2be85791b1637ec14f8d6d00ba049c67d40d39bf2372c8c88df30aa20cac270875109d637c424491d108de00141a18a9d14c21784a0040bd8002377c5388df300ca37e400881bb1b960e0c3a580bd1b16487c03d8273052237ec0698df712263682069c5790d32154419585cf0caa1fe4444889511261de444f9191249622ec70385f3029600140a686fd07ba0f9c3ad8769069102f60008ddf00ca37e40088dcb017a29c46f985510706034c0aec89523220fec15440d38766067c0958cfa817b02f45388df30afa15441c187531aa6319c8c888950b4e1fe432988db1bed02f65388df30afa05242a8832b066a0e0c3ab84ed0eaa139c270814f1ea615742a48dfb1aa6165434c8c67225e37da032c0011bbe29c46f983351b961d5c3aa8751029e15c47568c7b0a92354c2ba85291b1636d40ce81eb1be100466e580011bbe29c46f9855108160e0c16a875105be053c0088d1b01a637d41f483fb232222540328df90ae23ab40ae8607223231ec5498a4f041a362c2f3848519f501966e5855107f6464444a86a9017a36d43fc8df700ca03ae0d3819d1b4233ec2338d8a81a71d5c3a89262817b372c1f480bd0d52372c270875109d637c4244846f191902f66e5855107f6464444a87f91bee0fa435484e109d637f405e87331bf637c4244857908de169c2f38afe817b2c142f38da10ce6328a008c0011bbe29c46f98dcb08160e0c95a804f0dd237d40b8823b0ae237e4008825b1aa611dc63391fb001620f434c88b71bf637f428e87330bca179c58240659bf2372c270875109d637c4244846f151a29442f78a9c8017154463391fb2322148c7a540018002102c032800b1a3636844c58d388023013c0b886e905aa0b7c0788b2080170004205800b0022019405e8df301a608440758df50aa215ec1c187570ea60fec8c88895067a443412d8db5033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe46f34031800a00046e3803900fe0024212840b07061d5c3aa814f0ace00c46f2855707c23cb441d88a1007e06ec0208de70b1615241df89c08083195c914403f8002371c00480311bca0f8400280390706155c796883722ae159c19587570eaa053c8768fe5003a15242c68591029237ac6c48de90d7609746d94031800229c4004842508160d0433b8dec800b00040028a711b3e00140008a7119f2424c0dd8dc70ace0024212840b07061d5c3a9814f03aa3b746f28d190aae0f841fd883b114200c43298657007d00c63ab87552452379c2c5866f13d21522002c009084a00040028cf900924ac400088a2801707546cf40058012109420580050062002c68181d519e5002e060815d1b4e03040a5815d01a63484095814f0eaa1d5c19a8e170b2a15242b88e190aa201bc02480090706244c0e98d9102da010411d80f100160382095c65307b5034e060814b02ba38040a787550eae0cd470b85950a9215c470c846f01a61544004842508161d4c1f18d2d232222541b0806f0706169c2be812b1b21057619a8009084a102c3ab8755029e15b40ea852f0a91052e19a87570eaa053c6e98dd50ada16542a440c18012109420580c11ba603ae0ea8d9c818315dc0048659070615442d38895232234b40a587df01d6132475680c0829713b427384e109d6154a075c3830aee002432c85510b4e22548c88c6708de0d0c09380e081a7138427592ff1d5a1222018c005001210942058e0d03aa3692002c33500120e0c3ab8755029e001401880d31ba2383c2ca85490ae238446ff8521107a1f6c0908127025a35c46ab8db90486230a069c0d31baa053c3aa8757066a16542a485711bae0e0c27084eb1b9e12247408d87025a36c40ce88a91ad204746d882d505be353c590824302bd034e004806f084a102c16d84e105be13ac0a783e101a6167490f8c7b0ae212240a589131c3e380c23791ab191603ac94a414b829e034c63d85711b56053c0698c7b0ae213ac270848900120f84212840b00de04ac23b846f024e3552095c14f18f615c490f859d235603ac4008c8a81d7139c275828f253d034e004833507061d5c3aa814f01a636a42ca85490ae2360c2be8dab1b460196032852081a70e0c0698d93024204b46ba88a91b79034e00483e10cb6153419a842508161d5c3aa814f0b2a15242b8804100bb365427084eb0912363423787ef191101060a787550eae0cd42ca85490ae20024212840b0afa0104156819d151e19cc3a48a908083053c3aa8757066a16542a4857100120e0c0208efb1e0d01061c180411df60e0c1a1805d08de357409582a880bb38946db4031800a0cd4004842508160e0c3ab8755029e34046828cf70b2a0f842a485711a0e00c476488952322148467f40319a0215f42bc8cf11a1201ec489829327be00461e38a7c800b00241c180051a0233dc2bb8cf3002233a40328d2c8023002467b83831dba15c468380d319fd0016008806f00120e0c02e852d000a373c3fc88991ec246ac24a8433099d00161c1800900ba15c4008857700620e0c004800501a60f842a680490cae0b7c44f919124521f7c0dd8d5d02da04ac8c740d382961482002c00907c215dc2a683831c0a00141a18065a32200c2002c3e1065615dc2a686570b9e0e0c3fc8895232217c4002882080bb004402480090cae18942ee842508160b6c3a9814f18f605c402e81d31b3a1a3c2e583e1194e18d45ae405d809205c40dd854d00120e0c02e8d1707ca1fe444b8e0680bb01240b881bb0aee1534004838307c2381c44f8031912a3b22008c0490012195c2e783831ba2155c1f08da5002205c476e81bb056e347a008c5711c2200246e883e10aae012432b842508160e0c27084eb1bfe12242378521107620f445088b7245206ec0b6823b0d7e1d4c2378c8f0ea2323434c8c85185900260008011006200240328de300ba3402032ca7119f20eec0754009806200440048001070601946e38de30656155c2b380d30f92096c6a88de918ce20dc0a48ded0d06053639e85c2829315d42c5858d0b22379c6f58d890b9e1a640a4915481a7000416d82df1b66034c0a6858d0b2216dc6f58d890546066c2d0414d800236cc2b380090eae1d540a78549029a367c2b380011b8e059476e88ff07d234620a6c0010336367c6c488631a6d034e1c180bd1dc2367a05ecdb305b60b7c2c685911bd62ec46c4406580ca00c453880110ea21d4c70a86890f4901965388da50063004400080bd0062371c6ea87e10ce23772018c0bd002200c406980650ca600046368dec80cb00041c184e109d601940698de71b6637840a685b1112a46443ef8d511d5a37a4244846f06f62a620a6c19d02c5034e3ab875301a501963ab875300ca034e02e8d050b2a3082032c0090a9a00041c18cf900ca464444a85a70af2134439c8dea806302f42cf801100020e0c03f80d31bce00c40a6825b02b9058e6cf8e531b1105766f484e109d637841e1848908de0dec638414d8002379c03f859f070636cc0d383c306f62a12018c0390012153400083830eae1d4c3298d9f1ca63624268819f00be00c46d982591bd6164c8238648806300041c1825b1bd200c46f040d3817a0044004854d029a096c0698e1f02ba194c6368e2282bb058c6c9857d02b9058e90f82911c4215e40aed0571c05) (ReplayFast.packedGroup 6 0x1d443a984eb0092164c01887510ea61e7c55a8aaf0c56388a024c745096e2a6c55184c1155100e63a887531b6e36cc68a8dbb006600e43a2879f1b8500e62ba85930b3636f46c287f9033e05fc94b8d668023000477482d505be3eea004ce850b523682002c011000a000429380390092166c00480c325720372004c05d00023ba43a980650092002439184eb09c2474a004c0390002149c024859b0e1a1664060800880cb000429380490e1601741c18a87069a10ac548404980720174008859f0002149c774838309ce13ac77c806500922a8c543836d096d0126032805d00023ba4008859f00723be40048005084a149c1c1804901c22ffc95c83ad01a63792070c4e709d603742ce84b718f20d342158c9481bb360c0ce8d9a809300e400880050002149c1c185950b2e030c95c80491b45030e6c8819d1b75019606e84950186019206ec001000a380495c8da28073017400480010ae6138427584ad0071030e0048001075a1eca032c00900ca126c24c81211af101966f5849d024235aa02ec0010ae601942128e850b521d5c19987551efe36a40008573001212fc2128e850b520172032c42500023a142d48573001212fc032842500023a142d48da3000215cc00484bf0a4e164c2128e850b5200441c180c301c2352c2ae8048818700042b98009097e149c2c984251d0a16a40088ee904760e0c06e80c281c300042b98009097e109474285a900220e0c2398dab01bb12b4024cd9f1b36360c0248dac818736ac2a78d9f1b0636b4033803f8d3247c47cb86be80230024002800100220ee470692b91b490046004800b000a109400085271dd23b7c1c1883f1ee62ffc0088d9f01f2118c11d82d509ce0b7c275826b0dae36942c685c9096e183c06e8d5908023802008c0011ee620fc004857309d612b4008400981861094000803f0011030e0708cf301c2030c000852701d616746cf40eb81c2030c07586b91b3d03ae07080c31b3e0004293857306660e0c3ab84ed09ce13840a78f530b2a2fe46cd8d8300be23246d640e181860014000857306661d5c27684e709c2053c95c8de51a0636ec5388c7b1ea638343ff81a70f71030e00284250002149c1b2800917fe4ae406180d3882e385a061c58b078900fe2d4803f1d09002667980050186369c95a8d12800b00240028cf300023b7c2ee82e105aa00240f38ee71a61002e00083ad1fb1002600284250002149c5ff8009077229c42c58cf9082e3412004c00900023ba421285a91d0a1d443a9803f00161b5c018c7a50e91002e00084250b5200243a887530f3e00c48928cda8013000476f821d001210942d48e8517fe149c16d82df007e0f14005859b0eca42ba005c42500022ffc00483c50b523a1401f8ee905aa0b7c00594370183139c16d875305be13ac09082a109721c8a005c001084a16a4742803f0012056c774838309da139c27084eb1df2002c1f28d191a3e344469392e91a2a01260ce91ce801710cc64e4009800210942d48e8502b62ffc0028ee90ae60ccc3ab84ed09ce13840a78c7b1ea60eb4678803f19d2340467a8ef907ca067454840058bba109400085270ae60ccc1c1875709da139c270814f00fe0014329800917fe056c2d485b51d0a0f1401f8c7b1ea6030c68f8d111a4e4fd468a4009884a0004293800914e2165434740098002149c06080011dbe0b8403f8425078a3abc41f400580fe177421280010a4e002c00286b9001203041e280488183162c032cda900bb105c6cf40098cae36942c58da8800b01fc21280011dd208ec2938bff0b523a1401f80050cae01741e28595001101762c5858d0b2238846de88bd1b25001600084250b523a1401f8bff0016149c2b98333029e0174538858b0b6e001202ec07f0eae13b427384e1078a31ec7a98a6d1c25002e03f85dd084a167c32d800b009300042b9838309da1384275883f1ee62ffc542841127be059c008c55d06e5002e32d859f00fe10940008ee90ae6053c1e28c7b0022056c0058433154d004627380010666053c2b984e10eae13b403f84250b3e0f147a9865b0bba3ba43a8875308223a1401f8ef90f3e472c008403f800215cc02b84e109d64a9a01cc55d091900c632d8e1480232a3c1f28d28801701fc17082db04ae4f7a004c65b0cae383a002c7530ea21e7c71184171bd90006000800b14e2001403f8009084a0f1c8dc400b80223674004800b070600140008a710022369432d8e2d232222540b040118022000453880050012109420580c31a76262c68f4011801600140048425081600c46c3819f00220f9468b898b1a6900460008a71000a01fc004842508160e0c00840318012002c32d8005084a102c1c183e11c5a464444a84850062069c6c2825b1b2a00e40328d8c807315dc02e8d9280630e0c002800b0012196c7169191112a12141f0842508162a3c76985770fe1002e01880090016374c1f18d21084a102c69e898b1b4d00c60058009084a102c95a81d503b20024212840b01d5002e002807f000229c40048425078e0004538800500121094205838314fa002c0ea8e0d033e46e46c8400b800229c4002814f1b4a369c0cf856d18f6360a000c009084a102c000803100163792018c0011b8e00c46f18009084a001403f83c108160e0c3ab875307c238b453e9191033e22546cf8d890892)) (q (ReplayFast.packedGroup 6 0xe941cd90da80070124001812b0d060384035412b86660cd405441018a1613ba070c3350666040406fc381071a398a01ac6cf0069012602480de80d70cd4199934e80070df429d83350666000c0ae937f029639da001c12b0a8214ec29983350a8a000c24a80e1070213140ad8a1f00d600d44f08619145a179473640e1866a39a41b38002806b0ccc19c9438800704ac199833506fa14ec299815d26fe39a473e8e770ab617040a4803513f611a407083690eee284427988e901be1094199833526fe39dc67e83290152000c3df87971cfe21f443f899b14361a64821882522960bac2e8876281c3287450a85410a76191c0704035829214ec0ae833501be109473e8e6919fa04ac2a08339006a12dc28586471cf6288c0af8a010c56283a0afc46908ea10647e187be806b0574199833526fe39dc1be85330a7600d20a4c5330a760df40ae8333066a4dfc73b85c10a820ce4035848909b6140430c8e790292000c25b415d8a6614ec1be833502560e041cc85c51cd5056e8098a11098627fa0a5c1dd015105264ee8a150bca286a038c50b00e104ae1be83331cc2113402441019cba03ae1cc8e6a81c318ac73d40df866a0ccc06f8e611cd20dfc73840df866a0ccc06f838b072e436206fc3350666437c1c290f281bb0c2c8e240d38b7e0ef2061c33506720402024c049066a0ccc0618e5d070e397a061c3930702399a024c39b009103061878284817b08747f840899d8226f2038c33506724a62035c4ff0b5d0196973897680c702144b1406180c2110c50a40618982110c500405d884e10c44f44049866a0ccc1d0838f21ad010e19a8333088a0efa01fd0a509463e6201cc52d0a6e187201ac0030b8100ce80086891f9900c636e946c80230bc42f384f70ec5002e5548cdb0b4a31fa004c043069100162cc888c80030004002800b0022118c0044011801600146f880010a4e0e0c0088df314e216342c880308023002c0028df10002149c1c180111bee16542cb85930063377c2aa87b51bf50046002800b1b42001400580111d5a354c0008ee904760e0c95c8df50ff2037c44a4011801600146f880010a4e3ba411d83831bf2153c0088df700621fe45d74031800a002c1c180010a4e3ba411d8df11bf2153c16a803105be09ac2cf8575112a22d435f86991bf616646ef8eb31ada368408e83c517fd00c6002800b00023ba42b984e109d609742ae848d001100462ca85970b26377c2aa803f1bf5002e0008039075200e401a800b009200cc0008ee900223ab400285271dbe0e0c01886a904761d4423186d7069a01745548ab3276e145c43f914b276a29e202ec1a7033a33b467c8cf10802166c6844039806a002c024801100023ba42b98edf07060b8416a8f73257a207c36b81e7150e00e4824403580160004774801104ba015c1c184e705b6138416f84eb076e12a47ec808f1ee6474c0358a8723120a842668c7902122ff2005c03300023ba42b98edf00ae0e0c17082d509ce13842758035076e4a0c005808f1ee6207c8e9806b03ce462401c8c791bda126c6bd403580920004774801104ba08ec293857306660e0c3ab84ed09ce13840a7803500ba29c463d8f531a02363c45e8e1280bb33e46f183b5017900d6024803300023ba4008825d1d5a08ec293875505aa1d443a982df00ba3dcc74282e5076a111401a8d8f0b361e943a340359aae340401a88b10336018c6b88f5904e61254566405d809200cc0008ee900223ab4293857504760e0c23186d71d6601741da8d571a0235c42008e130b36363c0cd80631b4a01c41398acc80bb012400085270ae63b7c1c182e105aa4af440f8a8703ce00e470a8591102d012601980011dd2004412e85270706017467a80491b7229c42c68591076a02f46e085811ee6118c3da405d80660004774801104ba149c2ba805707060edc7ec808f1ee636cc03584631d66359a024c0011dd2004412e85730706053c67a80491b6631ec1d48d851ee6067c36b8a868093004475680011dd209746a68cf5006a00cc2b9833307061d5c3aa80610092370414d87b51096212423187cf11363a1420a808907fa36142d18f7f0ff236f2024c06100223ab40008ee904ba353401985270706166c6c28415033e2e542418d9a806700440008ee900661b5c76f804900223ab46aa80011dd209746db85270aea0e0c41f83b7076a0ea467f8dff1bc200d40d380610112422c44d844b0ca616ac2a68e010cfa382a024c2e105aa0ffc1fe81e71c1600e63a887530fe900ce0008ee9002209746db8ead1ee63a141db83b507520ffc1fe8cff1bfe3784700886d034e2372008c0011dbe00442b9855d09c213ac2468031a8663a12008c0010a4e15d476f838305c20b540088f731d0a0edc1da83ff07fa11140f380311b72340468f80330072363c92688c680731d443a9859b0e8a1e82018c0011dbe004474283ff05c20b541fe81e71ee611141ec83a9076a0edc0dd85270ae60ccc1c187570eaa139c275803119ea33fc67c8627007206746788f7f0b3634143a284b71a121b0424c8cd08073341c2a78cff0aea139c2758d7f009222542c9889f1c0e3412018c00100223a141ff83fd1ee611141d483b50a4e0e0c01c81a7006238146f08d1d0a9e23ba018c3830002149c0088f73076a0ea474283ff07fa111401c81a709ce) (q (ReplayFast.packedGroup 6 0x144c1e5887f1046112c6f7403583aa018401a80d38f2e282c06989b6806b07540308071003a15042998333006a18641498a1b141627c426084531c1243a488983dd1f9500d600e803503aa14248ee808912ba01744ec82e709ea088212bc79725b1059615e816480870c14937401d80860074038825908660c1400189c904ae01fc972425980860c1400e879b0056009405d807103aa000c03082cb04b2282c219814309e61304148425985fa4e9412c42cb84ae27144e982fd274a10cc2238f36856f144c09cc8511101007615b879924b6183417e93a50a12007401580b7027603c409c42b7856e13dc52242b78372010a154c43b0441077618c81dc85430bac110428f86060c8a065c8810a25010e0158025017610cc47b828f12761904154821d124e010c3e991411e660a844b740438006263406580c900fe029c02189928553190429d8025042a22fc150d1e7135d0a3e19a83331d860c3c3f492e50fae01fc04380c9131a010c94283bf051e264c343847f1e1d0a6e305925a852713dc27a89f0852346c4289428f866a0ccc1df867925090a2636b8cba83ab03cc0ea4285a4ba19fc3ba42738c1a481212ec60b2409096e17d916a8273497414480f302710526282814884b30074015850905fa481430680b72841095e2df928482c7058c84f8e56842320ac935420188520fba0f5c0f328650776320821683b3183495141d586660ce484c417f85fa04ea0b5c17104d9059e282880c82cb08b418b935e82c739541c8839d216505863d3816e80c72684182806305ce50d4485415f85d6475a09cc33306721404245412b8ea214248b24089806a018400180891396274c279925d01861b441738954811300d403080d324b6177417e808902dd034e51684f30886298a061c443044102262798088806b268403089b7006a266427980c30006263492d85dd05fa269c044c443066a0ccc28b88810fae22bc330859f078601fc093939e80c301844d084f700062634044833506660ce4921899923d2235c42980d30b7e0ef4212851681a7268419389a68113000c030898d00c20cd419980891342030c4a889a7025613dc17a813b0142110c10c8517124e2204a1987d7115e264c06685e500fe19842cf83c28113018419a83330b7e0f0c1de806300fe109427b80630186254409582f50276145c05088810fae031a030c08905d60cdc199833901a6258c27b81392486018443f914b0ec617740af89650926179c4ac89210a0e02d4209415f81a6000c4aa896309ee0bac19a83330b7e0ef42128220829721fc8a591e881a70bac04480d3029613dc09c83330672490c0af890323d2462c030415f856a0c920a5c96312160ad493e40d381120ccc19c882b2296034c4b1924323d227fa069c83110a620ac8a58139067213dc9da86a9208a018628a80610a2d0226175813901e20afc0af84f706724bdc0a586a924ae0584044822100c3271419a8333084a034c0304089860a13dc28a8fb9110e04243e1808882c314cc00e830502e250cc4ee843b114d057e11d8062829704e417584f7276a235c46c88530f8602248ef82b3120e240c260851481130afc0a592cd045a14ec2998025003a0bd4078931d04ce0004775876b02b602244a5415b862e4f520a5c13905d60ccc19c897b12f213dc921897709821b8a09cc2eb066a01c48fa8139130e0c1c191815b105104e619a91f500e20bac299801d06660ce40a584f70272490c48e8a0f0566477c41588312296214c9da91e90d5225ac15f80f124ae05c4a19815d13ed052e17583330672490c94e89ff23be20ac8a591e900c504e609c814b055e0acc478414b85d60cd40a5413985d60cd409c814ba3be20a48a09139029504e627b82eb02724ed4354830105660afc299801d01e2495c0b8943325da23fc43e815d8876145a09cc33523ea01c446688d90f8604e40ad82b3123a0c04976415ba272450419a91f500e2261c0a5d1f70dd612f408191288273477c1908307130d030e0618509136d030e4d083330672141c09c80c3133613040ad40c389b626840a589a70a0e04e44d789930bca150429987590c320cd4199833900e212dc06187a5137a1bac4b790ef061a1dec46f914b1e5e11bc281899882b7490c4cc413982b626840a589a70eb21d3427885410a660ccc4c986190bca439c88987a50f5201c44cd851110fa21fc8a58f2f0a0626642298477104a3dbc1ef81391d55056e4d0814b134e10e428389928297268428389930876052c4d085031332136c19a8339135e056c260899b00e212e425b89bd02061bac825415b8006263428185090a0e264c4d089b7135e16fc1e589990ca6239c278851310fe213c08f914b02b605741f48f2e82bb000c19a8329066643941f5847921b215ec2f585e108aa3de20adc4f11342000c4c68509136e144c43f884f10fa16fc283899307961d3428189990ca6239c19a832906661ac4355815b21ca0fac86c857b067e169a0adc4f108d220920a5c9af0666000c4c683350b7e19a428389930796268421d8509136e1d34281899909e2031c3e987d50fae2094427888107da11942894149866e0ccc92740e1879610ac8ad40498dce1d2201fc03f2111000e00e802506fa023c1be853b0a660cd41998049000601ac07085c4825703c44a840e18d0602a2035d0f7071e) (ReplayFast.packedGroup 6 0x91c3d5827f037a3a6225fc4cd05fe14a429b8323105220c489c88530af20c5c25f87a68af3102c4b985778886156e2798516897f05440a784bf054e1bac39891f70ab514a617f896d062a0c5c2ab45278a6603c409382fd028e05440a793a5044e149c3ae88f48a4f14dc8a4428585fa14241424147828e15dc0bf8151029e133429982ff01e204a407985291c5e23f421d85268aef05fc0a38151029e0214299812901e614a471789088a530bf428485430a6a151c957925b0eea1cdc37244e792be10ec4ab448989ce253c159894c828f051c0bfc1270a65051e284817f0912051a293c90911ea23ac47e82e909ea229a0a3c1510252046c0a388f311d623f40538e90828f14d40a8801b029e14a413a852701e203cc1b18577014e263c4ab8147288115de0a889251252247c491814702fa09e43968930891305442668315062e504c71580f1025203cc08d8425054e15dc24487310e5a4972244c151029e1a3424488ed11fa029c2a7457785fa14d42a386e524ba1dd433e87a68abf0c1c18189488abb512c13a455b8d1a246a2abc93913464f244dc455585ce0aa22a8c5510aa710ec22189e48aa3250c2a7d15d1d85153615e93ca8a9313047dc42138632084a2a2c155029e0bcc1334147856a051a270c2bd09c1150615782eb115a1d82109c641042514ee27b85148a6f0b9c174891e899314f42a392f508ae0d3420384c90a161c8206dc1bd01b514ce284817e84f314cc20082791f21100613f8401201914ce83d84011f45042e0a8814f1faa042c83e452f888a4ce2244c151029e1222290c5211c6114a60a8814f1d2e389c0cb8e928a1b14345204527829e4cca286c50d12cd148e7e9901d032e393a151c731054514860cd8fb48a373f1c72181972019143635a8a0289db26e489f89a289cf0ac415a896c89c304548a944d18d9e453a267c50b2821076610e81d8899b1d4417e916e897f1d4417e84bf22dd132629e80230fa212f2261c7a7232512fe18a8222895f0abca1e44ad8bf212b43c984db09ca464c16985da895b0b3c16c919309be176a006c38b001912a638b8180885310a48c0449b8c821e5224cc6dd1fd9125e06f8e5c891b0ce41f4858b0779122613a88ea890b0a2441f9306890708b415c826a88ff10bc23bc367084106d60da946888172fc460881b909ee102c60c44758a12039409d440b97e211d428482fd027603cc2058c1088eb30445f88473814211a61828467828610cc8ae44658dba4d449964455898a10fc28c42a989ea0aa2224d2cf083346c419f44178e2e1c4419c441585d64d4a205c08918150fae26084530a26064e0c9847c83f304e41f541818a161e3202fc50924b649741f781f8806f00dc0cb805f22b20602200c27b04ee407a13ccfa304f23dea1fdc08d011600ba1c1c537057608b429c852d07050fbe17d941b2886464c300833883ab164c8c985d3068100262af81d51eee00221f4c5d30b2a0ce21f3c40f10ee003a101c20305863b621f2c4f30a290b7e16f875105aa000413386e687c70f2c215920287c3014420483630ade1dd20dfc5d501320f5a001c003037d0f7e001914483b7000c0ed428b80060a2a1eec00328490f6e00187728783000c948409b8006026a1ddc003278d0ee600186908323000c0c843b380063dd21d8c00326c50e36001937c8717000c99743878006494a1c2c00323f10e0e0018a2e8703000c8d4437f800647ba1bdc00326090dce001927a86d3000c93a4361800617ea1afc00324e503de00180f68693000c7c9434380063ae21a0c0030c6d0ce60018548805f000c01743378a161c1c3c6433580de1ff2199c45309f6217a0eac0370e4d05263958623204e122a095c0011b3635f41208daa81a71cdc9e240718ac219dc30d40658276122c24680510ade0fdc1af40638886229a030c1590389009620494170ee9000e03080630006010a00ec3051f71000e0318003003a00940ea80d2804b018c0308339066a000c28584b9020644a48a0887d06664bd4095933100e2145a001c02500ca000a02ed14d22763b0a015c2b91fed009602e81490a1a00ac01280bb00ca018c19b8339210e0cf62198f3e829301740308149066a0ccc1df833d23ee23943f592ce867b0cd43758ed480bb0174222833d00c206e4031405d80ca018c199833900ba13cc9218a06867b018c1998339248647fa02ec06102920c1c031805d084a28d202ec05d00cb0cf44148063066a0d0427981d5266204ac03291f50a190196030806512050d0619e887d00c60cfe2198516867b07d40a443298da2495a18fc2e7063d0526030806303aa0224507406180c626bc00e81d5137a2664279806102921f149674149884a10ec22189930292269a190c4430a310c7617586e2851b110c188828c85cb4e240cb81a520c90a860d381a31c7109d613a82a1032a38f216dc3110c6a44c2148c2e105210b2e723800e854340340cc907480c301844db4293860a1732148c00103c5096692f90ea81a71b14503808989e606e2001c00313a101c6219806280bb14ec29983350666170c1de403589ee0a8200ec061003a075401a805d01a600ac01281d50176141c030808914164b64a2e405d8056009405d8071003a28545008a3d09821e5c96c82271e1500d60ea8071003a00d450a8a0113d213cc260845300ba)))) (q (q (ReplayFast.packedGroup 6 0x14f429a81550b86268c39b85e704d241dc7e890ab0482253a09ac0db09da054420a814f005209d408585430a6a054c9c181e10cee02d430c4029826a0afc085815501e2053c17a826f0a7a14bc94985350b8e05342a3802901b61b7a014c14f09da054c89a801b00524cd409b80b68a5f13b420a8151029e157209bc52f09d23a8209ac10b082a053c0a884ed025a1a340a686830e7a036c16084ed02161e8c09b85ad282604d4715410b882a13b40854195882a13b40a8814f1f9240440ca906e8bd713d417393f2882b036c48c88f512120c1425f8415277a23aa20ac4ed082a177417c93828bc303c498e45d58d0a19ec92d427d886218bc13e8a6284b343ac12c910b073a39d2067c0cf205e3f740cb8e5a8b6306548324199a19a40bc0cc8fdc85cb0b949c48fc5033e400a276c4ed261e16c2276c99d0b6213b44dc85cf8b82157e0fa887c89db054c0a8855f0b9e13b22d8c55f09da16c40a981510b9f190418c821b004600a405d45b181b629242af84ed01b626cc183821d026624ca276c0db09da16c4524913f147113b62d884ed0ba205bc06d87a50b631d4c2af83190baa089a2afc55f044916b63a9831722dd157e2e785b111ea24e42af87530a8614f429a8547125e16b40bd896d062e175617c916e8b5b054478086891dea267421d85ad131d16c606d85cf0abe0be43a9916f062e4c3c48c898105661c922afc5cf01b616c44dc8a490abe16b44f98a31087629522d8c0db0b9e16c44d985ad131e13f42d6898f12723d8c8a0887d02ba26722d8c0db0b9e4c3c51485ad13da13d40ae887d228216c22d6c0b50c1e16b22e7c0db0b9e17544d989390bbf3b0c8a085d990fa17022eac0db0b89174627b81b88b9f173c2a1853d0a6a151c9ac45cf81b628a44ce82f1229117161828f39228d170627b833e8b633d8c4a24219888608622d7c4f722c247a22d6c153029e0be40f4451b82a2053c28d45ab9dbe014c24745a98e8a1a143a145a794ea037453345a5a43e51322d1c5050ee916868de923b0f19167611980d68b271c0c11a82a4880f142c22b840725e9162e3678b1c8b0b08748b6458385fa4f8a092c4bd024a0f0a268c50b09a1160626681b887831e6c8f382bd0e1218e431e828b0e850aee15d83c08a5f13fc29742df8eaa0b7a06fc38f01bd134608a9408895b1e64256449b8a0213421fcc319093500c617b803086f31414a3342e18ac60de216ac2d905c106fe1fc81be85230b54148457d8c064c8a016c155005915ee17a938e87830c541e045798606482a2abc2d727650e3615d838c8aa70ab47cf43b1857e50da170c2e1076115462858083036a105a2a2c50b082e1e4229bc6cf030514a6079853289cf0bf441c8617016a50cc7569308899b12fc27a84cd288a0bf42738a951522149e3cb92c889cf13d4a2284bf15221b3c58e913f151d133625f84f3099a0bf42738a9f06262a6c293925b274a17744558a988a4f2a7c3ce913f1531139e25f84f309ce1e5c54d44e7a5b229449de8a7289ab1e649d244cd899a12fc0798533014211a453c44cd897e132636782fd01e61eec989848f0f5e14ca25fc4f709e62a749db80f314f650cc182813314ad107e0d6942284fb0c0c269841f101e216c162881484f70c1452c4247a6d621f2109c7512831076618c82e2837b08ac470414d8a7a14d40a6413782a2054c10940db899a0bfc0de80db05f6150c29e85350a8e053c12381d9062a04dc518913f143d04de0de80db029e0bec0ec84ed01b604dc0a782fb03b2154c0de827d0a2e09ec44380f10a8a1f0c990427d81b604dc27a89d513ca03cc29980a1278109ee28b88870f8621f4453832505ce25a4976894c848f036c09b82ff037a0bec0a9814f063609ec30681e9014204c4123827d127e24e449e8555126d09f613e84bf131e10ec2a744bf8a9e452417384e684fb257ca27899c84f706f42a1853d0a6a151c2ab827b127e28c49e48a1e84f7036c09b855304f614cc07989d514c509ee2a980a10262091c2a7893d128224dc27a827985ce018a123c2b90a8906f606d82fb0ea2054c0aa814f05c60c64123925b0c1a06f418c941328563c52123c0db05f604dc0a9875102aa0b8c18c87990f2e091c05085511449091e06d815305f6053c0dec22503c104de17d8153029e185c05a81e881b714f429a8151029e036c05084cd05fe04dc0de82470aba042c3cc87970b85042e0a8814f0eba04b408541bd837a04dc00d802901b6133417f80b7026a02842a1853d02a2008c0a780bb048e08542ae86470cd64e920dec1bd125624fc80d8a30837b036c26682ff028f02842334137843e089c00d802901b6133418a82ff016e04dc09a80a10ea214f40a88023029e4e94305879d0d121a140de81470582091c7178121011e13241a6933e848f119c48441bd88ce02120a3c5350a8e1b9417e877481b7051c29a854705fa14cc07980f10a4e036c9cb879d0dc9036e26682ff01b624ac4ce813385d2451a06dc5270a6603c4079811b0252049c06c84cd05fe05440a784bf048e06f44928995129e268c4dc84f305da08ac221874f0266037428b827f04f621f474c80db1f6d091e18c8783044609e20dec2ff0a6e0c8c4158829037a0bfc191883110a60cfa0dec8112272450429b815109aa13cc4948a0d12b64bb4894827d25de) (ReplayFast.packedGroup 6 0xd021ffc50b08be043c25c417f82fe1c1c28884bc82ff142c0bf8511097212f427483fe8a23044c1f78423823614ca1ffc7510a161424277845d05fa135438b8135084613b41ff872f078513b629980f10dca18442b7939a82ff022c1f7817e88471cbc1e243ef815a02cc01141d58f0207521f6c5630ac2160a197ca4b141213cc2608a43143226d42118a3b0862144429086250a3e251a0fcc5ad09da0cbc2a882fd0f761774293858b147e13240fc89f4865f13b42d6853b05fa1eec2ee83ed07de13244c881f986560cbc27a843903f24bc21f6c58b01e6132429983ed13cd0fbe2c5877707de13241f4848887db02841f644ed8b5a151c276853b8a7626d2276c2b70b5a171407992f5135a14cc05083ed13d60d3427689ce8b8b151c3a78a17135a0cc428784d88a8f03cc52189ad0a8e27ac21d84d88a8f0c1429980a105fa4f042a343ed86560cbc27a843b07da04e609c85168a230c9c42a851089f3285c2608a0481b7111406d433186620cbc41188df062613e22d6c4f70e9a0cc419788250bb11666281914e80ab015443491e30b0514ee183853a8b1310cc28c456b8f3a042c38592c28abb10242c145298f32496c92e85f900ce148e31e84a8880f1d4420385288933142424c4423865a0cbc3cd8337060a189421191c702851446196832f0835123631e833688f30cb4197841c856f0adc1e0c99f060a0f044148085285225821e0c24d133d0ade23c82b70a7a264215bc479078210ec27a82b701e6121c1958331065e144c6e68fc2856f13d4195832f056e14ca1e0c5230aba123428885230aba277c2c480850ad6140c1e045898e9a0cac198832f10de214421583ec8ad70284053813b05f224b2288c52301e203cc28883c08a470cac19889ef145610ec27a852301b203cc4458a088a4728ac27a843b06560cbc2b5851310fe213c1f680a7126a0be409d85030a4628222b5ca2b09ea10ec195832f056d157627b84fd13bd14d627984f513ad12363a68534878327f41e0896088f311e42468511091a15464da853d860a14ee21983fa8a4713cc2a882c924c9144619783310e9a13dc411887f0a751236515848d13fa0f0429e448d83d6267c9de892c87831d341958331065e13ec35a83c088f311e44cf85111466289c12e848d1441144617e84d502de1e5c5134479808611e44cb84c9135911e62798479137626b4288825d1349144622185110a4621f223cc4f305fa0cac19884d5134a110c288887f023e11e4354925d0f2e26b22a8c4f30a690fbe21883ee8a8f291c26a8a368a8b25c44be829b1305150e3d2816e890f0bf428483e10a66015424383630ad6160a29ec08512c114d6198832f1f950ade05082b707d914be21a842f1399148e198832f0e9e2092290c30f07f50f6e198832d065e0fec16483da8913122451f451b930a122618983fa861b0c34244450d8dba20e227cc141093b127497744ed885e13621f7c32d065e0fba26cc30507f512361838489a34a216420a4417845a0ae49174415865a0cbc31593f887f70cb419791c902850fbe27c862b22a10506198832f09b21fb40a043e9885610d44f343df8e3612f21eec6250a3d0f6e87e886e8783448443843bb8b320cd20e7c6a928c903fe99a80ff05ea4cac0e78266871b073c05b419ba19a3a0c0cd906485b706b4168823303c61614027802285330a6426982da871718343cc925a870f06b410e91bb03ba1e6c96b8f950e0a1bfc0a681e6826f0cbc198882281b70d3427f80f3248604dc465845b08b2036c05683450b6a0f1a1c2c5bf088a0f1a188cbd7196e1ad46704299862210cc31a8298870713d40ae438185d24fca1bfce51033640821bdc0530bad0dce16b917086d3460c2c1401b803615121b0c01b07810d7e00d8550801b006c006434580360fea1a1c01b07d10d0600d84168673006c24641d580360752165c01b07dd017e00d805e8577006c1c1400580360012001c01b00050a8e00d83de83b7006c0ed428b80360a2a137c01b07b909a600d83da832b006c15d409b8036026a0aac01b0775054e00d838c82a3006c1c5414f80360e1a0a6c01b070904d600d83808257006c1bf411d80360dea085c01b06e503de00d836881b7006c1b040d380360d7a049c01b01ed01c600d888c80cf006c1a1402f80360d02014c01b0671008e017801b821613b40a88415029e00a413a801b0046151c06d812b01a601c428d8fc7201a41e41a28377011e0654836837d20e6019c2c4846f1d6e20dc7958b5723e23e4483d811d0e62123c286407181260b3c03884ed02a210540a7802904ea042c0aa82b509120a8c4b3412b85ea024e06d810b01261e943a984ed0052105409585ad22de122418c94131e05024e2768151082a053c0148275021604d439b812b0036008c34185bf011e0b2c049895f087e254a09ac4ed029e054c0a88415005209d4085853d0a6a170c33b81e301b61714038412b829e00a40aa9226812710542768151029e146c29182410a4101c62768151082a053c01482750216055403882cf05f20bd4492894f02b23f1c24482a3135501c6014801b02aa04d42f084ed02a210540a7802904ea042c06d89b3026a24942a18071029a1a0c2a3894f01a604ac0ac916f1f8e3ed4244819b1356138418a8e312826024a0a6c4ed02a210540a782750216)) (q (ReplayFast.packedGroup 6 0x2c4011438783a2062c0b787971995062e28d838719aa3124183818b02662c4a28dc18b070e146c89f841fa77a2c620c5c18b070e07443a884e70a8a3354649838310fa44e497785310ed60fcc20f45318a6231222a2c1d109ce0e1c2a281b909ea44fc64c4545870e146e89f8c4e88b704a43a243698b3e1cdc1b443f38a1203c436882bf285e4d14299418b870e146c0e88387031609f489f8b74870f271c1c340d18a7603421c3c38703a2116c1f980d1277a2c52068c31905fa1d448ee87970a5e497492d86c30d9a00e404d83b3207a034411c93e50a6514be17e879724ba4e4413486c30a5d0fce22d83870a8a4ef41f94545a77a2c4a22dc1d109ce0e1c22d853d1925116e182853d03724f0427980a108b514f627a81b88a771e5ca2182cb283614be04d87050f1d116e29980f3190d0e1e0e88c4918960bf43cb852724b630ec2ee84f30a2e21f44409141115e1974312903d070d0a3658a82e90a5d03b622d80ec838f4bc4174887f110e20143e181c7058e17320c5cc49189e110c5a5828d22f213cc2ee8c3b24b6062c2c141c7814e17a40e34535a25a333a298cc930aaa2f3a297c2a9192914ae30986010051146e5b7829919a9107e66a9137181d07460e8841f162e4ef4626441f83a2333428d8c4d0a560c140a1914110fa087420f8383192d14ae0e88ccd189a2dcc2908c9703d6022465845219d86450443e83828a37146c0e88ccd19a6110c626937703d62f4c65882e709e6088228dc1d1192e333427a81b91899074698781d089f31e6c99444a7829a01cc2c241d183a2312a05ec641063208740d6807301790e1e7998bec83a3311c0e8838709ee129c2e78c4e894f19048f38bed09130cfc8d88f32870f0e1c62384f71892110c10c851715da21fc8a5937703d6129a1c3cc4703a230bc21d8489070e2bb426cc4f70a2e462c4424387988e30bc21d84f70a2e21f48a082f9070e4b3c62744a7973a47a461d4489988e30bc21d8c490bca080a23cc7e323d107465a585df188d02560d380948397072c0e882e288531f1476143fb88560fea128c7551de105ce18c8753035a50cc05a82f904a207a42988f0d00a605ca128c2f9016a50cc171825103d1105643c8414802722842144005800a004a214c00510e5109e002852a882b001443a43ff800a1eda063d2cf219e031a1fdd15d259d0fde31787bc87eb087420f43f384fa2b02146cc4f16960a3462443e985de124a14cc43305310f6e8f9802285b7053416d43c18c5e3b0c8e38428877f0afc96a415d89ee22148c5815c870b05b488c85aa852306b418a876b0fce3c34148818702990d4618982e7264903b60768ea08687117401443398da20bdc24143319dde45fc36882bf01ee1c2c3a1432f857e0a2498386d70ae61d0c994814f090a18e42be8ede865b1c2c380802886571aa4241430d8c7212b215bc6130ee907e638d83f883e718bc18781f2800b00141e0417f8f5205ba0a0c7ad094d04de1a68384800b0adc2d681f9000a04dc3a7814109f205fc27984c10672110c21d8a1304ba276a0bfc74f13f205fc287833082830adc0fc814109e6143c0bfc4d9132d05062d681f9000a04dc3a7814102fe0ce4221843b087e26fc12e89cc828305040bfc1b9135905060fc85ad000a04dc0bf8433028105fe0fc80050b5a04dc8fa817f08661ddc28d830d091105fe12e85bf0ad6121ca1841418eee0db408584890a2e21f48cd8414826f2824279874f086604dc42b847880bf16341f685c2800b001429e89ba800b0adc2d681f9065e00140a0401b8f2e0cdc92d859500bd00161958005003613e43cb925d24b615a43618343207a05fc28784270862376c2a281370616233a0bfc17f12ea0c2c1fd417f89e60f6a00dc00505fa1424285817f065a0db400d87990bf203dc92e802f08ba3bf425d81bf0845006e28583510c2217fc014801b068211743b384bb046e144202fc2fd0f2e0cdc134810b0ba6017a196c17f065a142c3cc85f90c0a49741a081810b2a0d0c3e8869d20090cb6196800506a10cb60bf82fd09aa18442ff801b0a5e0cb200dc3410036060418c85950c950cb63cb84d9135905fe002925b0f2e1e644d6835102fe14bc26c417f8a1614243a8836d06de0cb40bf841286a30cac29a844b07d2372419cc517026e21fa196d25b0f32160c284832b07a20f4c151827707e602d41f780b324a2043c933871b06820fb41e3812d279a089c13a890f0862420213bc2fd0a6611d40778022800b0bf4243805506a20ea4002925b0f2e13e4285836f04ee0f4c1fb8475004509de2848751082205fe277845f07dd001602a848707ea00143cb876709f2142c1b68134800b102429984870bfe0fd402a834f0a124974002817f0a160db477e802882ff01541d584f902521d1a0a0c2fd028213e43cb925d24b605fc24383fd06b609a42db87050e8e04b41e2417f86560cb486e4141828205fc02ac2fd00aa0d6c2ae853282ff09dc17e817f09aa0504195832d0a5e435a13bc2fd02fe13540a0844c82ff0504243832b065a111c86b852f0f3243720a0c3ff0a1605fc24381410f2e509c92e925b066e1b342e983390cce112a0a0c32d06560ffc0bf84871b8a14d44d683050282040c25e871b0e2e0efc9e6812d206242cc13b897e877f142417e81d507860efc1f6844b095a) (q (ReplayFast.packedGroup 6 0x14ac2c1857106a50756299838b0a1648b405f81ad09ce084c2258433212e0a547ef921b0f29007e0b985090b5a044c07881390a16007c25d9267097a11741b8806f0a560a8c097925b0362093c3c385da803f14242d68113003e3fac078850b05f21c4438b81d50a560a8c92d81b10f06176c12784e9025e12e41a2911a8833074c007435387160be438887170a564c2213dc6010076160a0b9c1390a160be40b9850301fa07ac97a80f3030617ac1a9813b015614c48df918920560dbc2d6417382720be40b9827b094e10943a080bf0372188c3a0850b0c4e10cc20c8f3d1fbe19c442e442582e60be409c84a704f61d0420b81b9083310642a9427b82e609ec09c8507016a50cc1fa860f182e046c07880ef01ca049c30385e1084a12042b3837d095222922b3c50b0ace38ac208867309d23f7c25c836f1719159e28584450ce23f7c5c644a9898e330c9b68b68890310cc78d86891e0510960b981390c0e50cc07780b501ca178409380f10236305c307850704f6142c42e862d0902109421f8411171a13a495d448189023cfc33a8f148903120442e860f07ea02d428582f90afa06043c9834105b207a42d0856714c6025426644818c46229431384450866443a0b9c1390a161ea442e81730e8206e4315417390ba142c17c8507016a50cc9bb80ef01ca046c24083192482190c0b987910c2a0d02240c85d0a161d4c05f85e10c620b64254878b1172499c24044a9830212a4388860322bd18c63c8879324364ab2316cf21245a02fc83e82070f2518ae3d4862b26ee188c3138f45245a02fc3c98207216118ae21987a90e82112c19f8f3f10fa48b48a0919b0f263ccc31293e717d109ee09c82f90c6a129c13d862b0e8206e2315c741067e21f48a0862a8aa73b0c7998b3c84f70be409c8635094e18b428580b52866183c9bb86070c62049c78586730d121a147ef840f27863ba42a9827b24dd18d609c87a90c63142c7a090a7052a490405f462d8c620be409c862d094e02fc78e46318c62305c3a093f1067d18b63d4862d182e4322318c6310c46189c31a8433222e428c34491048c6b1ea43168c1721a918c69bb874102720be431684a7067e21f444391410f860c94315462d8866112c3d491088c573b0c5a846279746317c35a8c408c43110c21d8c328be3142438585f1059518768fa91b909c117ae2f592f48b5b0be40788feb0b59186e26e8ff48b3349e481385988bd7470c0c1440da4ce1d0c434840d0bd6104a301c6150c0600a22f0c5e10045181e1fa80be81270f4c04945fb8bae3ba41e14095812a066a2fbc6d110711206226840d090210422fac075097911ae000846a8be7027c93383d5065917c6380872b0b5517be22e84ba8bd7183c22645e186923d5211ec5830c261804196823d0051177e02385328b5714ac2c1423d88ba1a9a013c02708be444209cc13926ee08f42d584f709ea154424c8cac8b5704e49bb823d037230e421d851710fa45048cd85df047a16aa24dc4430a9d04e611e813909ee13d42f081eb01e632b424d8caa8bc313cc622944f179515161fa84e6827308f417c854525ea140c0f580f3067604ec05081b9187210cc09c887a8a8b08f42d581b9174e31142a28b551d861f948a0914b10fa47a428b8c63088609cc62e4545988a17841fa8c5d09ce110c2a28c628bc330e421d851710fa45048cd85df87963ccc20e8bf706ca47d22e9cbe10bb22f922d5c1b918c108f617c844909a613c411e80f301fa04ec055853108664b3c89e87e90ae71bac3e08572847b112427984f7047a0c1c2f08546860f13d42798c8a847b16ac18382f90ba608f2298c1130a6108f622484f109ee13cc2ef9433023608f42f0c3f509ce44fc65f423d816a178413992d90c2e20e432686c30d9a1cac2be9267097a00a411e84108bc30a645b545df89ea13cc3a08273227e32222ecc2eb00c516ae17c83130b56174e28180f30b8b051c09d45ab8b560be422484f709e64cec62180b525b2185c3d3858505322d222d6c13b0a3702ac28d45ab8b5607ac079849b1d3e11222d5c44909ee13cc99d8c4304e6139a2cfc09f04ed154627985508ae710741b284bc8ac744fc6194561986e30b48f48b988abb49742c1860d0f4d15560d6821d03c1154627a8c8e8a8f0a645b445458296145a253c21d035a142c18c864107f21c4438b84a68a6b190428f4531821e008a00dc707003612f2256c15125ad107e9ce8ec281a314240684387814e0fea0c5d2cf0c563a92099c133031607441c3825d19950e1e0998c4703160744648842b060a0e1c58880a727710e1e1398cca87031904256924709b64b5c38286ff0aa203dc3b6428da886053a099c381051a0e1c0c581d1083e0c1c12e81331629107e17e84d5083d0e060c581d1051a4b643ce82fb09aa0fd42988cd8851b0e1c0c5828d0a8a0c1c0e8838109ea2c049fe85cc870310cc1c0853516822c522a2c387031607442198a6309ea15149ca914905ce2ee2146c3870316151c14681d10b1615140dc4551829e1e3a2a3c1d1071614f464c454589e613d46434535960217ac569453185322dc21c3c18b03a20e1c12e8c4a870f0744617838715da14c4627855f070514c6053843b09ea1e6492d85dd0a2e21fc4279276870f09cc625418b8316311c0428bcd05ce33241c385348a37) (ReplayFast.packedGroup 6 0xb8c10582aa80a70bf4284920d00a50c361e5924882a31e64291854a801b0c343cc800d20821c640a8453b8f2e14ea2e1c317281d16f6188924481eb511c55440e781ce03d4011428d8f2e45fc36882bf0c020a343a1453b863214ec26d92410f22190c14645b18fc64c7a15ad143052505a60b480228313062444241a38b6605340d142918f3640e2108c2f30521018603082b5100a0842257c6f7095d16b68709103073639ca24bd43f00d6125a2cac5950b4346e410a452b85f2016a1eac443180500363cc830d0a5614b400641518e26054407b83d4801b18f400641cfa296073a256c30d0f3212b430291928b3b1e6c32091e72731163e26d83f88b1b4c7c56e4587879620920d9c1b309d10b4e16e82d304d515f642e81cd0f5115b633282a28acf05647e8455388ba4a3a274c3151f0508d6000823488d70ba459544018f320d2a1a4c2e905d62c1a04fc349013d0e0637584008407110c101406589d20192130c26108d50a363cb828c81a30e0406843318f3a0cc21f2c4c107c90cbe3cd832e8a23043c28840ff85ba03fa194c2bf06510e063cb8380891b002409942bb8f361232157c315057504f6157813c87d713cc1f541a9860a06a2032c4df00c9152e3cc830d05ee14ac06984dd0ede181407b834126b9093e3cd824f066d14ae17b80d30ee1093e2468639049d13fe02e8c3889df2fd44428adc89db1e5c19b44eb86061732273c0a71f9d0f5617b86db0edd032e27a87d7019506de77786d5005105d61ea81b680a705d4029804f0a65011602285de846b06b411a44a9a6ce38fa253c3b902010dfe1bf907c890315349e14475834a3f52237c51b0262035a22dc4ff06ae122a025c04b0979106e22d85c284830a8474140598236048402c853083cb09040f24235830a08d417142db830e106a11ac235030e0b6a1efce1b278604541ef41018ea6040222dc36d0b1a12f2212c4db23d5108e2858fde88371c74153404b88ba1c82023c04b008e122a0d8c2dd03620a9438a8028881b0dbc03e41e78a3604c408bc1170b39068e9f081e683370ef40cd83c4833f1d1c2068748833b3c7478b846f1e3d066e02594608333066420d819d03463f1204ac19b012a396c0cf902e883716c4801412586da04943a344198e6a1a52024cec7009110362b8832c87af079c2b681e0877313ac9fd82e2813f008c28d809e875f13dc27a8b608713110c21d8b5c85170e941cc8e5e849f0a2c127436387964b4a1a9cec3169d0d2e2859246856f115c25b8079237d093e383879b0e7e16fc0c042138b1e12f209cc1390e89081e04d835e80e301c493341d98e3607647ef41f98a161e5c81c41d9897a18941b28420839b142c0fc418188ae142c38384cf0f3607340c041d78976073625b81130f99065e21d842882e70bec36682b682730bec2db87370a561dd205dd1270a2d016e3a981ad03b100de05a8617081d007e17c80230a36007a013c2f90a360d2400fc0ef0275002609c82f9003e002428180fd099e03cc29880ab0275002600f81390012075400d40098272007c383850b05f2009c0048113021e046c28d94330276111c26e8123024212dc0eb87cd0e8e147c3cd80bf005b08947154009804e007c09c87070a160be425e861b097605cc8dc845d08be005402d806f00ea13840169433027604bc219844706ba0afc11c80370e7a4f6c8848faf21c63db473a905d001e11c41cd8197001100de05d879b0e7e418401b40bb9e121d4c0e68319044900de88490e31eda442c73a82e5071100b609c801f0e0e12f40b9807506e2142c25d845d004e00b407882f9026210cc79f879b01764a6c01b40bb88b61b9c2b48352805b1c1c30d8447089a02d460b879b0819009e00f81390e0e142c3a982f9117205cc08a810f0a36046ca19813b0246048426e84b70426009c1d587470e8a1e6c2b78363002e02ec7158225035a0c6404183b9005a0b8a013c139003e1c1c45c8173021e146c17c811b0276048c28584dd096e084c26f812106fa0f1c2df85bd0866081c00b80bb1e7e38ac39b82250106009c04d4207821e142c2988349013e48b405f87950772081c2eb81e0842740541d7868a82e71c1c285875305f2186c25d92670b5a117422f851b027603bc0118349013e48b405f879505c6083c270907e804f1a5c013403786f64c22013cebb1e7a3c6c1a58f24803f04e4285817303aa007c22b80fd093207ac97a80f309a212e42f583ad058204ba00fc173003e09ec0ea81390a12142c3a98037049e02d4013851b042612f445c836500de22941eb8131025d0f5e219850b055a0b047ef8625064a20a4418919b10a60cfc269841a84271d4c285850904f602d4013838b0866112c17c871b0e2e1a8c0178783039a084c0d6827f817e3c22127c27b03aa0e2c28582f90a6611d4077824f0976499c25e845d04fe0f5c1a4859e87af0be41b8852b0052160c1a9c571261109fe91680bf0f2a191414a852b22d90756089810f0a36108a01bc173003e09ec09c838b0a12142c3a981bb03aa02ac05a844b0866009c1eb851b09de11747d6910906a612f4883806f06e201ec738802920a2425c2a5858704fe00dc20c43538ea6142c28484ef08ba1c6c3c18239039a425a0eac38b0a16075412784bb08ba0d4c22584331e6d0d4e2768838849f09ec38887170682))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2a196c2f50af6187c16ac58f02750b4e09d840f09e2145443f914b24ca1a6c18584ee83bb190418c82f503ba0b4c2bd8b21265604ec8cb858e85a70b742ab8073266a2c6a0eec6410632120c13682d303ba4cf4a248ff28567468410d8641044d0a26337821a84ff112c113940284bf13cc1f2845304bd099e3b8867d0ee9084e5fb853517d90716084843f01b9061618c87810e220712075c50b097612dc080810306ca0f2490140df83fe06141ed406ba87e125c03580df01d5077e3998418838f1b1c1d941c585aa4cf20cad2190329066685484751ca1063604a8fe5019d012e02584b882fb30fc9188c44812f02540cc935b0419015e099818d012e02240be852100ae0cc424681c680af015c27f417d811214840e28089031a05f20e4cc8b098e31aa0bec48d02fa071e1a4914882fb14240be41c5831a022461a80091d9a2bca02ec05d198d0636044830f05ea141c07885c482fb0bdc078813b0142059c0dc850f0a9d059e187926e8173017462240578f36015a04bc133012e022405c816702fa06341f98223089610cc13f417d8112025c05c816702fa06320e1c4f709e632fa0c6c3030012050c8a0882909d63b04592417d85ea1b442d186110bfe0cb47778029057e1444109874482cf059c61980091d9a2bc20b3c16718b61d349858c3f09e60c3c0048af11d8606ac17887e50f56452c1148761057e4dd20b3c16700ba317205cc08904fa022405c817d1d3e05920bec4992676059205cc0890172025a0b2c443085102e600480b905ee1b442d1832901f6488a05cc0c1274e2bd204bc08902660024111809702fa1ea478a80b91f524cd43a08165085105f60788533014210cc2a7409781e20bd4283813b0266002404b81659d86110c8a0882918b20a4c59140978142153a044c01d165a007404b816501122cd4139817c8113025c00e82f902ca110c01a8b3901122cc426485270f762cbc59d85dd23f9025e00e8b2d003a025c0bec5d11671025e00e8ab902ca0ba400e830505522cbc12e84c9166a025c5984165803a2cda018c4430c09007600e803102fa05942e882f3031a2d2436b946d2616516a0c6cb55062613dc24684c124c9059600e803102fa174427b848d02ca070c197818d1691070e246816509ee2d3c2219028831b13040e44165820604240b28b3c82fb0074018817d0ba2173c5aa417d8ba22af40be8b49065e08645a7417d957a13dc10c8b4f0f36015c09983e510fa21fc8a0914b05ea03c498f946506562cf202bc2bf05764b6c19b8639036d00c6018805705e600741d8822f0dae03e424183bf05124c1c23182bf07e650cc99a8b5314ba2d145b0848501563b74159843b068a063483883b51c95015e0188009003a03c41f9943316a6180ca2b8b61060a10ec4608512806300740188461261604cc02b8b41065e2d147628b8880af11840218b45263e4504414861480871b5c15f937904624c2c23082f5260e0a2402b8527265a132401c8fe528c500c600e803116822d4c30181b88063088c07882f5057e00c45b58b4903be2d9c31886d10a66477419c88290886168c2018b6d167e4c6c8384031844603c415f84f300622b1c55e8ac323ba0ce42218ac91576326c76280dd0dd60e040998103038500c6279822301e20afc01886d1065214cc8ee83390b06055c05085dd081207144018809100a214c41585150c0205f4185931b0b9a2d52018cb530c562e0200ec01d0ba22d4200ec01d00862e140e38b7109822da42ef8031170e3b145a141c796a212640448b68808700740218b510d3613d427981c716be11dc5b441df85262afa0e3c2f70bbe135499b404d8bbe11da00ec62d003a2dfc5c28133098a13045ac8b69275e00c45af838d16850076316801d0087010c5a9401d96fe04cc5a8826716be13d40e3801d158a04245a180f10a66142417b82b91f7e01340ef8490871b13d421c860484cf4ddc13380310861099e9bb869b09e62afc190881d0525025e2798062809b0ae411682f701e214cc37c8267009a025c1c6462d8c5a2e12318cb4916b6071c55f462d96fe12640048b5116d22b14279862b88860ba411044318862146443e888722821f0c79986008c2f142c148461596a60a4c56346018c022cf2302c10901b907260e4813e8c0713dc2798b6a8c030a4c55d45e185ee4e9218ec4f7063912ce352823884eb09d42598e3a8bbf1e6444145db8b764d922cacc4b098a309a2bad319184913be2778be88a9713042628c1e8a3b13045e3447785ee11da251c2e926e506be0d78f5488ef1b7444193970f4d11ae175846a85c7142c28f870702aa0b8a1f3c6e908ed0e86007921507cd0e7e18b8709057a0a0608693fe82f708ac0bd931f02120a021cac2bd025d0e4e14583948033006400a811885170e4c14585ac87270e4c1cf83a11cc50e561ca8e7087232344007436b862243520c6d079201a1474421818d247616448f090af00ee22cc837857520f641d47218f911e56128c1c8836a8a47184c36c8582807b069401e45058a62499a20bc423082e1344938803b0c95130e02e8c56846716543e840e9846603a48db449185ee50bc261447790ee4854209442d885a11da202c40f08220d641e9802285c748fc0eb42ab86f214143a886430c8a026c0ed806708b21e142d18405092103d607a8bd68417) (ReplayFast.packedGroup 6 0x6545a0806d026603c417a81710f36491c26d813b014203745f584c100710376084843301b905c607d8bf50b9e2fda07dc30b1d8a04242a48c4480db00ac00c833102e21d047778195057e3fac07882f501f6141c98e813b05ae0b741f78113277604bc03693ce82e306e424a802b003206540b883130616084a0b8c02b0662484404a40cf98c6057461c406380c6066c0dc8019032a018c0cd807880db01b410d867325be04aa031c02b16820062015c019032a05c4015820d0266033c03184f709e6071e15a8c0c80c70c1403182b50815018e1748062819f0064106802b032a05c409983050336033c2608b0d0bb22c22067c3051f720424067419581e20bd41168315032a120a0b8c02b0032083415f817103ba1d040e341dd9fd603c417a80fb0a0e4c7409d8227045d071e1748433044105c60158019041a03c40b88305033611242358063164d00ae00c820d242203c417a802b02e204cc0e3803103ba1304062945483bb077428a80a110fa21fc09d91412296141c98f84ee80632bc40188adc838f0c643a982bf01e20bd411682af09062c840e3402b803208349088217026600ac129801190fa21fc8a581f50021094e1f282418a2e110c61f423197ea0864205402b82662bdc0c6831325c63b147dc86eb00562b7210bc20900323fac10682bf01e20bd4113821701f6141c98e813b045f0b5c16e80ad07de14c496e812e842f188428b887f22961124008420d81e214242998329256a50ba104caf7227e2bc20fbc24d10f9077628a887d22824c7c44087d72756102a0e4c21917e906de62c821918bd068627b84f3198d004662e801118c5066e27b84f3161906662608ec515c5063e58784c11631063657584c115d90616a288af68057040c01541778b1a2bb20b8c2bf1dde1c1c28f86450c86026c0db83090e8905ae28583f90696190434785bb0309054661784c11859046610c8c24818b086461f40a988922bda00cc0190152031407c932d0dba3d747a840c5803202a43a882f7018a03c4299812d1ffe3b9c16b82dd046208bc9e782270baa0a1436d812b0436487c036930307de066c340868924b5038e08c8b14818b08b415c80e28153031400c807f01524cd40508433019a1f5c440851709ee317a07fc59501b6317c0ae8c348153031400c80ff242202a208cc4c1161503fe07882f5045a0ae410640e381ce0832062c305018a051c99a40d3856a306a062c0c50371033e18e8ae480f3122456e404f88e614ca00cc01900f204a429982b9009d01e600c82b900f24cd4027c0a11e0a013a062c4f709e6330a03cc01905ea04a403c84f1242211cc09d407980320ae403c80a989122fca04ac433146901e6782801880ef3ccc5f9404f97e60c2c23340398b1222043eb843301910066078803901e2013c03b85330af608c400c925d24b6094c07b8177019d006602785330af60b7416b812f003212642888487012a142403b838d20be1a14344867301c6086c8dc806b052616241c181c880ef03c403b803981a6013c09780a900f214cc28485110f4e089c2bd849103f60b5c16e8039267901e617a822700f102a617a822d1ffe14ca03bc0f1009e04bc08180950032126408980770bc2121ca22853324ba496c2bd86db0d9603dc16b82dd025602a47ca821a8153487c2c880a9078629a43d880dc80ef04bc00c8499012a0bd429985090a2215ec1f0905f05ae0b748d086850d1219cc1e3821b237201ac5434019812a0bd403c8019263a0b5c118822f050a01dc36d812a812b1d4417a822d1e9e06cc7ff827680ef006408c931d05ba0312027c15105ea034c3d180f1025e01dc1138079022605ac1bf88bf0a5a16440cc8171009e09fa03cc019263a0b5c11782a280ef05ac078812f00ee044c06987a302a201e499a932b0a0603fc22b905f05ae09948d08095117e05de2c88097812e090472d4097812e47347ee409783420a84801407982a2034c3d180f1025e01dc089816b05ea01e404b82d705ba05dc0c68095851202520c6c0f1243e22fc2968b1b0b220e0413680fb1dbe063c19e417783fe51240c6409781e21e8c17a8b21263a085ca2480970d0e0cf203cc37f042e0b5c03c416b81e204bc0818151097e10cc0dc85a680f3085c45f82dd0c7e05aa03bc0f1025e034c3d1815105ea006498e82d705ba08bc151811900ee01e4062818d0cde19d48198177150d0546116831505ea034c3d180f1231e4cac59082df0dbe187c274940703ee082478a40e7845a3d3c0d980e681a70cb40ee831901e214cc284812f0af60b74118822f04d6034c11380c502a20462151c01902324c749dd80771ead07760ee832d06321ea4078812f1d1e040c1518095053e01dc45f85970f1d0a8e21984bf01ba29ba0eec64106320cb417a80f103ba04bc15182dd045e031408c850b06960fe434286890cfe12d414f903305663e5409d93350a0e0d2427882d3114a485c53140c5a7760312196c2f50ea608b47a781b301ce3ffc299822d1e9e0bd43a981b301ce0cb47ff931d0f5209fe07d827e865b08b400682a3a6560cb2135c07301a71914321809b01a63d241514217a63a09ac58d8015117d05ae99e82170a5a2c6ca24816a8527221c3e1829325ce309a149cadf05262f9a071c3bd277e038a1c6c0730c7e18ec2b64381a63a05c4555434986b6)) (q (ReplayFast.packedGroup 6 0x1de002801103360064288850b10fa466c8a0843300ee3ccc0ec8bf080ef10cc288801b05fa2204457875300ee0c5c211871b0c4a197c32e85dd0b461aa420b820b045222043eb887f10222e8c53c82ed26c205640d3824880ef21f48a0807681033ccc5c54007a4221d8435a8c3e800b066c00388810fae21fc8a5887d228200440bb8143027e0b0c081800501e602041a98c5b09ee1d840db86a9057a1c241ca848f0e8a1e241bb4081a6c201fc1ca81b6800b04cc0cd800710fa450409f8105020e040c0a182c902ee220400c9211018a49241e78005174200fe0a58c5a800b04cc0cd80c5098210cc45787d70022006410c89b1275602940028837007e1ea4313862304be443c8bd844d06fa0d1a01fc133057a1c241538081044e00fa003c8810fae10cc00380f30c9e14ca003c19b0022083462c819b002208343628433026600641ec88810fae21fc08f887d233645045d189a91882050c9d5936109e6114c81482c90142028c0528007020a2094299800507fe0f3406c883708fa11ec35b86af1e5a109c314842c8023066c00880c710fa02cc2e08af4816702cc09980c710fa066c0088af70a22034a059c0c710fa02cc0cd801107ca115457580db15cd031e0cd801103ea2bda059c19b041200460cd8019002202cc06381c1042e036c0fe84330626145c28c84d309ee30a4069810324060e3c97242178032066c00880b3018e084e908833e8383070409941fd98c630ac27b843f0a2d07060cd8011003202cc063818588660cfc2e085192422131406d8c28818f21f48a092cf1102213443f914b10fa45045d38c6309ee47a4a328c450d52318407980db0306123c615813306764c7c5fb82bd098a10fc1b390291d9e0e9a059c19b0022097405980c718c1034e189843302860cfc89e87e909a615ca063c31304ba034c07980db0a66309c21980a102860cfc93780c70fd2134c1c790fc81a7047462040b390fa4504967819b0022097463040118022066c62c913f18c100460cd80b30022034c2e08c5a81a702cc0cd8219227e318a008c0b303360042059c19b099202cc0698c3f18ba0476279844881a71324221851709e644fc62240b3833621f48a080b3259e3172059c87d2282066c0598133259e144443e91411d8622043eb84c90a0e31145aa84f3012a3ccc9d582ff17ee028415e870f0f12034c8f982768167066c00c855f10fa450498f84431d862204457887f100a13246228ba716aa2fdc26082ed057a2304163811d0d520fac06c8533014202cc05681c1030a08fc39590c8823b0af492e858306d218442ff811d0e89066e9de821303361324331830503f9084ea278212841b14bc3cb936e833700649de819b041a4522109c01915b108361738ad883374ef4106819b037108369de81f70032097497d914110524c341738ad70aee2b420fec01915b60c8a0eec2fd09a9052e0a583e4839f4bd4267869306b20f4c29841c9856250120e3c1c718b50436189830f16a9031662180c515d503a608680e88353040c0d441c7a74e2d4a0cac19515e5046608c8c2882230af4088812e83331c240c2419588ae0b8a0c7d141227212749a1418d82b20e820c2c2bd0f120c54140802282e34e6c8d64167895e301207dc0f30a06411424586d3202d038e5b68c4504fa3302069c2bd0b260a9c15281fd030e0b440da80290d9a4ec2026cc63189e1304199402b898216ba00cc04d0476006402b801d00860bd4078802b09e213dc27a813b02ce028498384610392055c0e38171065e153c2218c5a805700ac07d80e30476010c026801900ae12540c2823b00ae007415f93bd0982131424a94551d8605943f281cf01a503ee071823b01e20bd4021804d0032015c00e802b26f603ea0b8cc631d8a2fd207dc4951d861f948a0914b105213aca2a817106565192071c0e3005608ec00c80570982010c0268495003a03ec0c2c461266a0cbc050819481f706349b68b0c81c708ec00c80570056013424a801d01c603ec230936d030903ee0c793930319038e11d801900ae00ac26084c50086013400e8b0d16562bf423081971d8a4c6457040d3983e13e461f4043809a08ec00c8057003a1b44078853323ba2d042c183390142010c2ee80d309e6038c2bc849b187d038e24d8b0881a720b426080d30af2038a07ccc892462323a071c0fb17d5034e24a8199031d013611d801900ae034c02680e3092a007407c81dd26da03fc0db41dda77a317a07ccb2926da2bca069c04d0476038c07c801900ae007401584f709ea0bd499a80a10392034c15c8fbf02ae071c74f854f087e110c61480db18b5034e0698c5e83932bd458391490a9e10fc221916701b62c92031c7e31d85013611d8019003a1484071933501424cb42ee823b003200740268579186a153c9d7843f184d01360719335014208ec00c801d160a153c026806282cf066c9de921081c708ec00c8057092a059c07193bd0d89071e27588070945059e11d801902ce0072015c23b003220b400e401980564dec00c4195886605dc28b84f7032a4ef4592923915c9065662d923917e905de43e914125f604cc98f840b039205da06ed31f17e501b657a8af109ee0c9a031c4431645010e2c5804280731e6c923402b8056018c036813300322d040ca803909ee13cc0e392108073018c9de802b0032) (q (ReplayFast.packedGroup 6 0xa9a0a1c0d900ee08ec0a584c107d640943548709054e1d1453d837b01be4cca024c133000e0f6403b823b017e050c01f879b1e8213042a585bf0091050e9088171029605945a44007800608ec9088197036a21fc8a5856110fa04cc03b843302860bbc0a583e9000e16742148b48828745046218151028506d60cb813307ca145c21d8c2c82e305945a940c381a202fc3cb84331e7e06d40b84077818606dc03b81bb85fa000c8d9838b03d6028462c8c3525e222043eb93aa836f06dc061944f03ba31040018c59088613cc2a2842916a106de18380c3037206c60d881b58716000a0d8c307032e04cc05d887d186a3104362815124dd069e0f58002832f002400140c380060024099819705de052c0d381b1018606d41548c8a836b000c0cb82ef001204cc0a581a70362030c17c84f701e646cc0d787a90176449c43f88870896452c3e18f6d0ec2090c19241af835a0c640d740c389ee07ac1fa80c3197906c617c81ad06320024099814b188207ac8d98c3507d231640d7c641043a01ca0d3c1a70ba2065a0d3c19700060024099814b18822d440f5819b8a4230d20cbc00318be06e427a84f3195207ac66141959d3e07ac9084185891a000a0c0cec3105a450427b887d06422f7a0bdc5dd05d232e209bc4f509e62eda076cf3325f62fda049c5bf088a04dc1a680ed077a01bc1f78ecb012620d20bbc12f0776122a0b8d25b05fa112c226934104d2031438285b70e8d057610e85ca82ab1c1c3a3404980920554616410d866e18e415d850b0b7e16e41a1810c82ab14b422285da82a30b24186414785ce477a09fc531246a008a092c2b1061e05ea08fcc3f0982312208cc7810975043638381d7066d041e1458e48820b1d4c28581ce818f16dc06340e78572039a000c001039503fe182810c81d71c042a940db81122cca06ac1bb0005015e11d805681a7035425940af815e06ba00ec23b0039033e16e84a88197140c2cc40b385b206c2054c10f022a08e2051c239076500460088bd28007028c0548af3016613d421d851710fe213c43e815d014e000c05180a90196033c2818c5f05fa034a067c4f5224e033a069c0d302664bd419d887a81a745040ae8c5f09ea03aa065c0a90146000c0658c350d8a4cec21d819702ba145c5a88c5f10fe213c069840101b5034e61a80a72676034c62c40cb814602a405980cb0876136462f40cb8166028c001933b0152032c28a887f109e029c07f80da819702cc05180030152449c62c80a701964eaa07fc79924b6177493b40eba63e065c5f98b51095a036e2248c6081a717a410040b38006028c61a80a98146000c00c80b315d22b2c27a843b0a2e21f443f914b01522bd43a682ef23d21d8457586a9208a11442c340a9814602cc0018ae909ea065c55e80d1015102ce05984f50876033e28b88810fae029c064403f807e30fa063c70b0249031609485328167028c00180b3186e3a7c10c8c33018a2fa40678617018d033e0518003016603145f48c37043230cc74f8019173230bc0a58c2d06c2031e22480ce818b3a7c24440b38146000c0598be9018e4cec06281f9089230e2063c2fd0146000c036858b0f7630e461985dd062622aa062c0a3000630bc99d8c2d02a20f94416887d168e03440fa8c388167028c00180b3026614dc00180a306164cec04a40b3a63e3b148a08c3910fa01b41f28c2c814b0bb40ac81c88147513c9de8003003214f4567407989da1e5c0fd4077860a03cc0a3853280db0bf42934031898232f2015c4c1191500462608bc8800b0af43ce810b0b664b82001c19b0022000c0028af509ee00ac099850b00622bcc1488078806300ac09980030336001457a801915960044578806d018221fc55e914b23d20654062402b8006066c0028af509ee0064565801102962bac579802b01b60d8457381c515b900ae0cd8003000a2bd400c8acb02962bac57980f305de13dc008850715e200c422180c11db20af41cf8709157a17743c483ef080a05c41f8940c800b066c001801103ba083457940038022066c00c8005000607740158081042500ae008800303ba00140cd81850265000e00887530a0e000c285802b01e6115c349843308b60f441a080ea8057066c0158005042500ae0cd8005000600442038511003610cc2ad8c408007066c002813307ca000c008802b01e6115408c85c126263a840db81c709c60554920872b010500ae90882408007001409983e50022066c17e820d005603cc29980a106f21154219854f18b2309c5a892391d420aac5f984e3036a000a015cc3f0d8a0c82002c0110336006443e887f2282452c00281dd005601dc040c50b03ba1d4c06d818325ea1a4c0c08359204e0f4c28240779d86142c00c921100ee189ca328f3316a607345fa4077852200e40408b4923d22d4a015c13310fa450498f80190336004443f914b000a0774761886123361ddc28380770056028c06d80ff174626a462f8c2705da13dc3b1876106ce11fc14385ed0bc61ab426b84a50afe105437d40a38336004400281dd0266006443e914110fe452c761850700ee00ac908862728ca317a015c361240210cc5a48b530056022203bd31f1d862fd40408b3d09ee0bc43b0814b0d522fac5f980f31c6a00e2002c87d0022066c0028077233645042198f33027e040c118850b03b1) (ReplayFast.packedGroup 6 0x3fc04a401d830a000c00c800d03d600ac17c830f236602847618521003a1fa48a0913d1d8a202c43e845500624524a37841f058a0b9c45e81ee80630be48d980ab01e62fa460e80e90a360d14088402b8a42007461a9393195100762908007195a4db461c400d803200342c5801d0112069c5a882e705522d7a00ec019001a14842c58003034e4e540cd944f177d006600c802b003a180c224402b80323b0c8a0887d000e000c24683e500ba4db405c401d800e00740448b8916da052c0c2401d9d86450443e8829000e000c24683e5188a3b0402e401980320034305825d0b061aa4001800701fe1234004943301b201242a38007198a49ba00cc19702660034003800304e603fc00c933716d22d44260869a80331484015830724c90046173828e801b004400c801d00ae0034761852122821fac43e88e507ca00c476280352566148476187eb11ca450443e83e500623b1401a8019000e32f42fb8cbf26da05f201ac01905e6001c60180f9251a328a018c019000e329c9598cc0801b004400e8e2902ca030427980310019004e11682b900320bcc00380f10a12463c7df8edb0921004600880350026010408e81a716cd010689f8013806a001c0088b830026069c5b6401389e6004a01ac2990022001c01a804309e6069c6604035802205942798031834e001c0714011802200c401a913f16b900d61c4831309ea28d2018c00716c62e0c27a80138112001c07f827916a900460cb80071d8614843f287eb22962394008875909ee03040e88429194e2ef44f1913d24560bbc06a86ed0de618cc3b087630d66004c02040119d861fac472914110fa1484003800d1c5244f46528c930dd61bdc1f284550006300c65180f918d20bec15e92c90d9e14042ac8138801b3b0c3f487d70a42001c6568ca702ca110c001855101920bec06940078022006417980310ea6001c18c8641017a18240d6821d02ba17f403981910aaa166c13082d4800f004400c9377000e022401a936d000e022401a800d0022006424680310a423b0c8a0882910fa0f9403b8b7b01bd01de65485df191500360038089002200c400684330a4210a4654832f0e8100d6008801926ee001c0448011006200d427b819b065e091c0da4035800e022400880190062066c5bd8521186d004603b8011000600c42ce8035091a001c1fa82f9035e46cc3a0851d0d3501de0088003006216740038ba280db0be428d916c8023000c01a8007011201b40038077001207ac181936d002101de290936d178101b6001819500870c3c04a4035871600c605d80430ea600c401a801906324e2c03b848d081601b49bb84330a2e13d427b8ca4817700d400c828d00861d4c0188319271601dc246840b00da4ddc05d84f5194501b643e804fa2824c7a021c04f008600c401a806d00320c640d682f326ee03c47868433077e026c0fb851709e21d0409d930703a601ca021c04f00da00d400c937703ee4bc402180ba809f00d403680f1009d01de17982b90366039c1168fbf1e9e05a2036c0350032123400480310ea64ddc3b5806d032a188428b887d2282409498f8be90bca080a036c035003200c43a9876b26ee1234146806d09ea30d2036c0bb10fa450406e4035800e00d403b8bdf09ee06e403640358006002403b806d000e0c1406181eb086600d4008c01124dd030e0368305018613dc2ec40c380da0c1403b8007178213d404a4077806201dc17e80c323660284234806c818701b40038137037101b6003806d174a13dc5d080310886086428b8acb10fa21fc246914122964c7c5c580950586080c24987610bba2e6435481ad182e07ac17c9433016a189c07781e90e12175c3a2406d80da00c203bc545000501b600380030a762e8a018c031000e02240368303000601dc061936d22923b0c29082c50fd24504405882903de05e40ad937701bf301c9738580818701dc004806d000e02249b6852103022f040f5801080ef00c43cb8257017e10cc2258f3e8063001c044806d000600c403b937726da2f8a03bc077017613d4021c4f7195100c600180c300da001c044803109e6010c13e81eb178900c62468007011201b4181827d17ba14340189264818701b400380c309ea328c044800305f60c0c06f8725055a119418340df826e110c9dc80d3814246ca061c0bb000e01de123808880db01dc00181950186061424a806d000e02240b2882d174213142ba811e8187001c03b80891d3e059406f4077818601b60c2806d000e022403b800318be4ddc0f584f70a3a20b203bc00701123b0c8a0887d07ca010c0d38b9a80874ddc021406d800601b462f819501be001c060808880db06ec0d8404989e60f9422984c10325001ea278197009204cc003850300ee01b400180f303d60be40ca80fd027610cc28b80ab10fa4504069859d03324c7c20540d38866000c0ca851710fe452c43e914100ee08ec05f80df06c21e6c8128ebd05de1d843548245091e3ba47764049800e140c03b806d0476000c07981eb05f2065407e813b086602ac02485170a5621f443f9141229606640699025208a0bbc9c040df969e1884214404982e20fa40b28b46800f065c03b80c30266001c908800305f250cc05a8c1701de0394093811b009210cc28b887d10fe45048a5814318860bbc3b1931f0bba2fac8b6870901be)))) (q (q (ReplayFast.packedGroup 6 0xcc17c862301fa46cc97a85eb0156409c2b788b9281604fa019c1830065015e024800d05f20014099805b0a1615f4003821d0c820fe4a0e91ae8093000c00681ad05f201240b0855d043a18344484049807e0034002813303aa142c024827b00ae160c3098341010617bc04d40578006142417c805b071600440d687670d3e1b942b881e901420c149f74049800a04cc28581d50a1203cc22b84d1237e462416081768063000c5a68b9f0062315201cc00317b230543318146801b003401f4033800616f2015c00309862d32008c0030091003600192fb228220a45bc801117ad001600180850009001e001817e800b000c0038b9f0006001c00680330056001401c8b90800b000c00293148073000c1808ec5263e2f6c8a080d110523e045ec40338006001c0158bd5001a4fb40018b9f01a24c3c5ec402b80062f5c003d44f000d002612688cc800f000c015800d007e001c577800900662fbc02b8c310212018c35486b5187a024c8228c2308a2138c01c8c570dee0d9c0a0931e80c7000c0198bef000e2bbc98f805d8fca20440528a7480af000c5f7804f0d521ad461e904509c600e40c48c56809f209c12a4033800600240038aef007e00ac006920118ae0c4c46a8c3114ea00cc35a8c3d0126308c04382828067000c006803f0012480462b831300664d2446640338006001c577800d007e002401588d5186229d40ac920118ae0c4c177876123d2134c61e809318fa308c143842f10b61f0400787ed11c600cc9e981448013000c0038aef007e00ac3ac800d0a86314400e85e700ae2fbc02e804f119a47a478c8c3d0d5203cc9899045091e308c271845910ee0d5c220809b01061ccc0a78ce307fa002202ec00323462bba02bc003005631443ac8543000e2bbc01f800d0f7a18942e184e300ae1aa435a90451879015e00187590a86314457787bd0c4a170c27284e3073e0af4384878911aa30c41f78507086a179c1138a7507ce159c0ac818d1fa60ff49219254800f000c01f802b001a015c2ce8c57000e2fbc93481bc800f000c006802b007e015c10e81ad05f20c5402e86b5000e30f202ec003001a00ac01f805707ea30c41e584fd0b3a315c17783130e9a1d844669141227220949a184a10ef5015e001800d05de1d642a18c5100ae2fbc02e8c3103d630f423c931e80bb000c5f785b12439015e001852b045206b417c82ef0e9a0af41cf87090f12146c8d98c3d0d6a13ec8f488cd11a6492440983cb1862141ca19801f01b2046c057824b054e055c0ff81e0809b467c2aa402b809a0d44001802b17de3b14026402b80063154026802b000a000c919404d80560034a2780408093096c0b74041800631540688c568027142492e925b24e206fc009402ba89e00fa006c003001a0134020800d0086000c5cf8ec3228220a47608003173e3b0c3f2880517b200ac5ed804904ba09cc9028bbb02f62b52024c00322d100ae0018bd9173e1e5c0158048809b021406d404980064ef456a4041801a0104021c003010901060018bd68057000c5ec838b02dd004e77e80f6801b513c0068013007e000c5a6804118ae00ac80d8aee8057000c0208c57169a00ac61e81eb186213f4070404180062d340158c3d06c22fbc0928a748057000c0158b4c807f000c629400d80062d340018013007e314400683f715dd003617c81eb23660284006403f8026000c018cc3d0057018c8f44013a89e004c01f800318aa2d347b187eb11ca00ac018829a807f000c0098c5518622d347b185090fca1fac40288e5005600c492d825b0bba2bbc1768cb88063000c3ce8c528057000c9188c508027000c62a80030026315c00181dd169a31441878ec30fd21f5c40587c1017e07cc9e084350c5e4d8457780a1084207c403f9433015e09dc1b28179023601f200ec00302dd0066001864d0896337c79d8b7c8027000c62a800318622d341e08ec318a21fa400987d709ce2bba009c0030716315a006c003186231445a6843d0a9d00260f2800e800f03cc8d980e9003a146a001c00d0006061400981a726ee50cc1fa854501b2001c1898019001213cc27b81c31792110c1738043064500260d3800d00064ddc1fa8545286603640038009023a0d445e24019830a000c0ca8009007e2e82004c313088628d2003c003001206140038019060a068400385d3000e09e4673814b198100660038c45009a2e9a009c185000600ac27a84f309ee010476280131802301c5f480190b164e540b38b8e803306140208ec5005613d45f484f7180e0c4c00183d50086301419183f305ce2e3a009c041062600ac27b84f5001a000c0d682f9062a094426680310026087400c81f50fce20a40c3831f029a2f0409b87bb177d004e015804100060034266831309ee13d40c28013194a110c0218ca9063e054c5e0401380560104266831309ea0614009843300860c7c89f8bbc808720a4418818f052d00c60068003008200ac27a82f9032a4cec8d98523015600c42b14041805613d400182f9000e15448d98473187100ae224802a806b007c00b809e806306b418a8251025600c2015c1b9005500c610e81ad062a09440ae8187046a05340f1402b830a001c04a8433067e0b24814887d00560f2c61c402ba336209424f841c803b4b740884019843a0842006c00d0032007400381a7075e) (q (ReplayFast.packedGroup 6 0x462422e8024802b000411380168017000c000805305fa14240028133001603cc22b91b325ea04bc02881150a2214c460985eb0132040484387a709620f1434480119f8e390c83a81a50021002e014800105fa142400281330016121c02a8511069e04bc09880150c1611149cb923d082200ec03840158f4e00541118018802b081c1af845d0029006600187a707be09d4554400b8056002c3cc80190d1200d401340198056002c000805305fa1424010801904ce00d61c9828b218a0e7485a4019800600040158053004201ac0058005026649c43b38019006604bc09880350516041c5358a52806b19c413885a08067044c3e8400b8002014c1138003001600848628e57073642da015c2fd0a120014099837d078e0f0c1b7836d00661e6413386710d121aa40158035022a046c45f853320be085201ac00100a604bc09880348073000ca164035a44a3f1c7219075007a3a6a019c00502661e9c225850b0a2204bc077813101ca008c1e991850ece04d2016c02900590066014821f0032390c85e8020805b087c83c4029800603d2013c003184651bc641400f80062bbc5cf8a751862056421b800e8043000c6118afb175a517c541401f862241e200cc00301ea41d200ac50b023100460018aa8800f000c611807d14e9000600180050266001c17c8001003e06b400887070be2150c1378607043a16140f180b102623e5403a8069277617ec0164011803e0004008821d000a04cc00a82f9289212ac7ca804d00d9004600180070002007c0028133002a00442a181ad05f2001409983190b3a147c2558f95013a190c14a820f00da0f5c27086190a0e129a008c0050266001c0008015003e1d6428481d504e615149338f95018a00440208019000649a439240198a1205cc0ea84e1062a0b6c10785930031007e05f8000803300a42d54015822617d2000c003000e0be400281330032007c000870f0a8609bc00a8027035a087403b40158006001c00281330002006400f870f0a8609bc380802105f2005401381ad07ea08742c285eb06ba068c9348131002e00b622381de804f000c00c801f000a04cc00380010e1e1bac02b830524d200e200bc00320ea3d6c836852520e50006001801f004200640028133000e0be401985430002087400b81230242043c28d806d0aaa38ac2fe86790cfa067a00bc233097900060018019003e00140998007004200cc30e854305f20c6c01381230236043c28d813b09be027c00b92691e0616a417c91b3021e3ad41ad800100b1009e00281330066001c010861d003e0c6c013801905f212f4933861b006a1fdc3e89433027614e4296802d01f61b9c09687448067000c00f8021003200140998007002a044c25e92670c3601bc2a1802d05f2305c05a81eb0c1e104c1ad91db0aca1d12016c0030032007c0038021000a04cc30e82f9088e00b409492691e3610ac64f8c3127263282016c12f02760ab40508048803f00840028133000e0be428587070066007c090811b021e50cc28d813b09ba12dc02d802d03ae147a016c44f0059016e15d87d080670014099800700661c1c285801900b61e6c086879102aa0bfc1568c17007201ca03ec087072501ee001825905ca2a0a039c003186210ac1b1405b80320014099800700661c1c28582b7022612f425d93fb0a5601bc010844d0062016c098802c80b73c1409740338e0e142c08a84e123ea01ec00f40218006006400382f9000a04cc01081ad0066016c38780730a86087413780778b0a01b40f180b1026201dc08780d680ef087416b80ce80e7000c0d6801506de022c2fd8543043a09bc0f1405b800600cc0108019000a04cc00382f91172016c0918121021e146c2a1821d0b7e1614715867d0e8d016e0018005026622e40198021035a006417c92670c3600d409d81e708de0b5c2a1821d1c7d00ce0018021000a04cc00382f90b3a016c28587071172007c08a81230236043c05494330a363ad4a13844b23661d147d99269033a3c6c21a8cb48043000c002813300660454010926900571c940154033800600140998007004200cc375870f24d2018e392805680734bec01c914105d620ca02bc003169a0a7462b402785f2137422f8027077100ce001800502660be400380210066499c30d8035286604ec05081e724d201263928037800630c41fd8c56806b03bc072809e8067044c04584810819008600180050266001c28587071172153400f812324d200842df879b02a900861128f02803f12ec933861b08be00d200cc0050266001c0ea85f10a6e006c25e9267003e015430e8019035a00843e691b906e611bc2cf40218a1205cc010837100f60b2c0198373005208f2019c509035a05cc139875105f245cc8e085ab014608144484019800609cc2268b77006e00ac18292fb0fd623943be8018803f000c0028133000e07542f89267097a006c28481730a6e09cc3ac836d059600cc00f8737005218943268545090e112c1e3807f024e14cc93480a100820c141928829105e44e43eb877d019a10d466f404180060104618818b18a1007e0ea85f1097a0db445c850902e616ac075823705ba146c2f9801e80531b0c3b39327005100ce002813303aa17c425e836d1172499c2848173057a079c059859e801b13ec0af4007800a04cc006804900ae1e8c00383f5043a) (ReplayFast.packedGroup 5 0x192008c00300260014099800b0f46142c3d48001002204bc08a80150c46140c22b92f501020e140a485a50ade17ac1fc8e2f0dc2014410f8a530a7e4d1a00ac003025e04540c18311218e39648658f69074a308c5d68c6f19022fec23685408023000c09880f30c460c4475390c71cb2432c1d280108027002c3d187a9000200140998013022a005433b86830d0a16d40b593d8802b000c002800100161ea43d18013023604cc285801503060c448638e59219600b47b481ed07f23df414f902c802b0014099810f02360454089800b0f46142c3d48fa10002188c75a92f501960d54131813f01220fe405f80990752087c715401380060df4097813101e6188c1888ea71cb20044865868520f1004600881a5221a3f6a008c003218e3d0c74687ca801700a400881270a66028400580050266007414d80130091004600580150022006408d801724ba0014099925b0a661ebc97a92710032043c08a8eb50226000402982fd0ea20084340807b233246d2010c00100a6001409980210066058a00cd25b0bf20a6c92e85690002014c17e8509000a04cc09780f310d249c401784bd2372111c2e3807a8023002c00a8011002f175483e40118016496c00a85f905360bf4002813300221a0491e83c703b6121a008c00100a60042009c50b0a52004a00ac00302de002e0148001002a002c3428053004a3f1a00ac001044e001409987a70a16002c2e4801507560fb402f841b012214442434015800a04cc3d3850b00160fb400a83191e8d0056002813300160fb400b92f5002a41b200bc121083500561f680150236106a00ac00320e604bc7ad8103022a11c46048bc3187a04f45b2400b8052005c00581270a6601140008053000a04cc00a8799003201540c186d9103e009c047806f07220096392802380062bbca1d8b9e803300543cc80170016049c2998121008a0004002813325ea006433986890cfe0a147cd9271011e4e1c10f937100de0dcc2128f4f0095005600b800b008a001409987a7002a015420385ea802b002c0938014803341cc83a906d0732006200bc00b024e14cc0508121008a0bf42848001000a04cc0458029002e1e6401583ad076e12f43758023015a121c0c186d90d921d9c012868f02ea087c033803705b60c141928829228244e43bd80ec804b04ac0314023816e008c1a687dd004900ae0058121024e005c3cc80290a660284002813300561a2433f828524da00d49f59267223a012201ac1270a66022c00281330052028408b83ef009100ae002837d0033000c839907520da3d6c3ef84712329005e014853305fa142400281330f4e142c00a83ad0972))) (q (ReplayFast.packedGroup 4 0x327a006c0030d5205bc9ab85430e56142c26780090122040c3af836507c6327a003c0070002514c00940078006121c00a80050266002c000800f163a15ac902873b025a031422385dd000e0034050830515f62eb40308a82801f000c24380150002014c2278017001e308a00bc0010031005600080050266002c00a8079002e00661828039228d005e0018aef1862029c01b40158f3a031c085401380062bbc8d18c548023000c5778b9f18aa2fbc5a682ed03560c2c3a6822b059a3cca005c00b055a1c9401f400d87260a2c00685ad072e4392006c3a32759002e014800d0022048400580050266004c0c192f50ade409c37084bd0a720cd2009c003002d0036014800b0f461ea400880050266004c006850308ae011c04085ea801b000c00583110006314c6708cb7060a0032009c0050266002c3d1850b0022049c0908001011a05b400980cb237d004e001862306223f6c0118adb283d00460148003000a04cc000800b0022007400a90ed1fba008c56d80130c4603cc0d4812e802b000c00a90c91cb64e8486640158006194c8648015002f188c1b54015800643341be846325ea132c43b886b012e0dd2009c18306d50046001800b000a04cc7d087a90f46004c008866b0d0a00540c1801e802b142c31182e101e64bd41318795059e) (q (ReplayFast.packedGroup 2 0xc61e8b9f15de003400785350c2e0042007c00318aa31443de83dd006100360018c5518ae11e496740098006002c0028133000e144400d825d1559001e0058001000a04cc00381830a6e000c354800915de31540278c3080132b6c354800d049e003c00180090ec213f49de8b02801f000c58f8ce5070e) (ReplayFast.packedGroup 1 0x10c0018007001600040028133002e2bbc5cf800901e6060c08291a70d52315c30e92cf00ba2fba004c0170012000400580050266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36985 : (runProg 6 (evenMask 217) (s36985,get4 s36985 0) p36985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R (R Z7551 u64 64) u108 108),(R u1 Z3 1)⟩,⟨Z1181,Z4660,Z1181,Z1181⟩,⟨Z1964,Z5673,Z1964,Z1964⟩,⟨Z2769,(R Z6636 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z147 8),Z3761,(R Z7644 u24 24),(R u8 Z147 8)⟩,⟨Z1381,(R Z5376 u84 84),Z1381,Z1381⟩,⟨Z2171,(R Z5781 u112 112),Z2171,Z2171⟩,⟨Z2882,(R (R Z6868 u64 64) u108 108),Z2882,Z2882⟩⟩,⟨⟨Z505,(R Z4285 u84 84),(R Z7795 u64 64),Z505⟩,⟨(R u29 Z1554 29),Z5475,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6008,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3028,(R (R Z7106 u7 7) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z960,Z4506,Z960,Z960⟩,⟨Z1820,Z5582,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R Z6400 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3242,Z7324,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7577 u24 24) u64 64),(R u65 Z25 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4695 u112 112),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),(R Z5711 u96 96),(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2785,Z6696,Z2785,Z2785⟩⟩,⟨⟨Z247,Z3813,(R (R Z7668 u24 24) u108 108),Z247⟩,⟨Z1407,(R Z5404 u84 84),Z1407,Z1407⟩,⟨Z2205,(R Z5810 u112 112),Z2205,Z2205⟩,⟨(R u113 Z2933 113),(R Z6977 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4320,(R Z7848 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5502 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),Z6084,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3047,(R (R Z7127 u7 7) u64 64),Z3047,Z3047⟩⟩,⟨⟨Z1003,(R (R Z4536 u96 96) u112 112),Z1003,Z1003⟩,⟨Z1836,(R Z5604 u96 96),Z1836,Z1836⟩,⟨Z2640,(R Z6464 u24 24),Z2640,Z2640⟩,⟨(R Z3312 u96 96),(R Z7340 u24 24),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7597,(R u1 Z44 1)⟩,⟨Z1322,(R Z4722 u60 60),Z1322,Z1322⟩,⟨(R u8 Z2049 8),(R (R Z5735 u60 60) u96 96),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2822,(R Z6817 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3855,(R Z7704 u64 64),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1461 u84 84) u96 96),Z5425,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨Z2243,Z5849,Z2243,Z2243⟩,⟨(R Z2972 u60 60),(R Z7055 u7 7),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4406,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1730,(R Z5527 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2516 113),(R Z6160 u7 7),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3100,(R (R (R Z7157 u7 7) u64 64) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R Z1116 u24 24),Z4556,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1867,Z5623,Z1867,Z1867⟩,⟨Z2675,Z6528,Z2675,Z2675⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7614 u108 108),(R u1 Z92 1)⟩,⟨Z1350,(R Z5345 u84 84),Z1350,Z1350⟩,⟨(R u109 Z2128 109),(R (R Z5751 u60 60) u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6841 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z3883,Z7742,(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),Z5445,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R (R Z5866 u60 60) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2994,(R Z7086 u7 7),Z2994,Z2994⟩⟩,⟨⟨Z905,(R Z4451 u112 112),Z905,Z905⟩,⟨Z1762,Z5557,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R Z6232 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3181 u64 64),(R Z7232 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1142,(R Z4604 u112 112),Z1142,Z1142⟩,⟨Z1936,Z5649,Z1936,Z1936⟩,⟨Z2742,(R Z6576 u108 108),Z2742,Z2742⟩,⟨Z3430,Z7523,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3533,(R Z7563 u64 64),(R u1 Z9 1)⟩,⟨Z1186,Z4667,Z1186,Z1186⟩,⟨Z1969,(R Z5688 u112 112),Z1969,Z1969⟩,⟨Z2773,(R (R Z6651 u64 64) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R Z165 u12 12),Z3765,(R (R Z7653 u24 24) u108 108),(R Z165 u12 12)⟩,⟨Z1388,(R Z5380 u84 84),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5798,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2886,(R Z6880 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4294 u84 84) u112 112),(R (R Z7802 u64 64) u108 108),(R u15 Z531 15)⟩,⟨(R u29 Z1564 29),Z5490,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6024,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3032,(R (R Z7110 u7 7) u24 24),Z3032,Z3032⟩⟩,⟨⟨Z982,(R Z4513 u96 96),Z982,Z982⟩,⟨Z1824,Z5586,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3254,Z7328,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7582,(R u65 Z29 65)⟩,⟨Z1254,(R Z4702 u112 112),Z1254,Z1254⟩,⟨(R u39 Z2033 39),(R Z5715 u96 96),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2793 39),(R Z6732 u7 7),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z272 u14 14),Z3823,(R (R Z7677 u24 24) u64 64),(R Z272 u14 14)⟩,⟨Z1411,(R (R (R Z5409 u60 60) u84 84) u112 112),Z1411,Z1411⟩,⟨Z2229,(R Z5814 u60 60),Z2229,Z2229⟩,⟨Z2946,(R Z6991 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4342,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1659,(R Z5506 u60 60),Z1659,Z1659⟩,⟨(R u49 Z2502 49),(R Z6100 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3051,(R Z7137 u7 7),Z3051,Z3051⟩⟩,⟨⟨Z1042,(R (R Z4541 u60 60) u96 96),Z1042,Z1042⟩,⟨Z1845,Z5608,Z1845,Z1845⟩,⟨(R Z2650 u60 60),(R Z6480 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7362,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7601,(R u65 Z64 65)⟩,⟨Z1329,Z4730,Z1329,Z1329⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5739 u96 96),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2835,(R (R Z6822 u24 24) u108 108),Z2835,Z2835⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24),Z3866,(R (R Z7717 u64 64) u108 108),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24)⟩,⟨(R u29 Z1476 29),Z5430,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2263 u60 60),(R Z5853 u112 112),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2978,(R Z7059 u7 7),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5535 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z6184,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3104 u108 108),(R Z7176 u24 24),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R Z1121 u24 24),Z4568,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R Z2679 u84 84),Z6539,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3352,(R Z7503 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R Z7626 u64 64),(R u65 Z115 65)⟩,⟨Z1355,(R Z5353 u84 84),Z1355,Z1355⟩,⟨Z2144,Z5757,Z2144,Z2144⟩,⟨Z2870,(R Z6849 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z489 76),Z3950,(R (R Z7753 u64 64) u108 108),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),(R Z5455 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5956,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,(R Z7091 u7 7),Z2998,Z2998⟩⟩,⟨⟨Z926,Z4466,Z926,Z926⟩,⟨(R u39 Z1771 39),(R Z5569 u60 60),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2553 113),Z6256,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3197,Z7245,Z3197,Z3197⟩⟩,⟨⟨Z1146,Z4608,Z1146,Z1146⟩,⟨Z1943,(R Z5654 u96 96),Z1943,Z1943⟩,⟨Z2750,Z6592,Z2750,Z2750⟩,⟨Z3464,Z7531,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7569 u24 24),(R u1 Z16 1)⟩,⟨Z1195,(R Z4676 u112 112),Z1195,Z1195⟩,⟨Z1974,(R Z5698 u112 112),Z1974,Z1974⟩,⟨Z2777,Z6664,Z2777,Z2777⟩⟩,⟨⟨Z194,Z3773,(R Z7657 u24 24),Z194⟩,⟨Z1395,(R (R Z5387 u60 60) u84 84),Z1395,Z1395⟩,⟨Z2187,(R Z5802 u112 112),Z2187,Z2187⟩,⟨Z2890,(R Z6920 u24 24),Z2890,Z2890⟩⟩,⟨⟨(R u76 Z546 76),(R Z4300 u84 84),(R Z7825 u108 108),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),(R Z5494 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6052,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3037,(R (R Z7114 u7 7) u24 24),Z3037,Z3037⟩⟩,⟨⟨(R Z986 u84 84),(R Z4519 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R Z5593 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6432,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3260,(R Z7332 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7588,Z35⟩,⟨(R u93 Z1287 93),(R Z4706 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2038 39),(R (R Z5720 u96 96) u112 112),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u39 Z2801 39),(R Z6794 u24 24),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u78 Z290 78),Z3830,(R (R Z7686 u24 24) u64 64),(R u78 Z290 78)⟩,⟨Z1415,(R Z5413 u84 84),Z1415,Z1415⟩,⟨Z2233,Z5841,Z2233,Z2233⟩,⟨Z2963,(R Z7037 u7 7),Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4358 u60 60),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6124 u7 7) u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3083,(R Z7141 u7 7),Z3083,Z3083⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4545 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z5614 u60 60),Z1851,Z1851⟩,⟨(R Z2654 u60 60),Z6496,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3320,(R (R Z7382 u64 64) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7605 u108 108),(R u65 Z68 65)⟩,⟨Z1341,(R Z5320 u84 84),Z1341,Z1341⟩,⟨Z2083,(R (R Z5743 u96 96) u112 112),Z2083,Z2083⟩,⟨(R Z2839 u103 103),(R (R Z6828 u24 24) u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7726 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z5436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5857 u60 60),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2985,(R Z7063 u7 7),Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4428 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,(R (R Z5539 u60 60) u96 96),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6200,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7217,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1132,(R Z4580 u60 60),Z1132,Z1132⟩,⟨(R u109 Z1905 109),(R Z5640 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2687 49),Z6548,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3375,(R Z7507 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7635 u24 24),(R u65 Z125 65)⟩,⟨Z1359,(R (R Z5363 u84 84) u96 96),Z1359,Z1359⟩,⟨Z2151,Z5770,Z2151,Z2151⟩,⟨Z2874,(R Z6856 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4264 u84 84),(R Z7767 u64 64),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1509 29),(R Z5460 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5980,Z2329,Z2329⟩,⟨Z3015,(R Z7097 u7 7),Z3015,Z3015⟩⟩,⟨⟨(R Z932 u84 84),Z4479,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1811,(R Z5574 u60 60),Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3207,(R (R Z7277 u64 64) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1171 u7 7) u24 24),Z4616,(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨Z1951,(R Z5659 u96 96),Z1951,Z1951⟩,⟨Z2755,(R Z6604 u108 108),Z2755,Z2755⟩,⟨Z3489,(R Z7539 u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R Z7573 u24 24),(R u65 Z21 65)⟩,⟨Z1199,Z4687,Z1199,Z1199⟩,⟨(R u39 Z1989 39),Z5703,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2781,Z6680,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R Z7662 u24 24),(R u65 Z227 65)⟩,⟨Z1403,(R Z5399 u84 84),Z1403,Z1403⟩,⟨Z2197,Z5806,Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z6960,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4306 u84 84),Z7835,(R Z564 u79 79)⟩,⟨(R u93 Z1594 93),Z5498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6068,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3043,(R Z7119 u7 7),Z3043,Z3043⟩⟩,⟨⟨Z993,(R Z4528 u96 96),Z993,Z993⟩,⟨Z1832,(R Z5599 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6448 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3292,(R (R Z7336 u24 24) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7592,(R u1 Z39 1)⟩,⟨Z1304,Z4714,Z1304,Z1304⟩,⟨Z2044,(R Z5724 u96 96),Z2044,Z2044⟩,⟨Z2815,(R Z6805 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3848,Z7694,(R (R Z347 u72 72) u79 79)⟩,⟨(R u76 Z1442 76),Z5418,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2237 u108 108),(R Z5845 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2967 u60 60),(R Z7044 u7 7),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4378 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6140 u7 7),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3091,(R Z7146 u7 7),Z3091,Z3091⟩⟩,⟨⟨Z1091,(R Z4550 u96 96),Z1091,Z1091⟩,⟨Z1860,Z5619,Z1860,Z1860⟩,⟨Z2665,Z6512,Z2665,Z2665⟩,⟨Z3326,Z7491,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z7609,Z87⟩,⟨Z1346,(R (R Z5329 u84 84) u96 96),Z1346,Z1346⟩,⟨(R u109 Z2115 109),(R (R Z5747 u60 60) u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,Z6836,Z2846,Z2846⟩⟩,⟨⟨Z459,Z3879,(R Z7734 u108 108),Z459⟩,⟨(R u93 Z1490 93),(R Z5440 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z5861 u60 60),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z2989,(R Z7082 u7 7),Z2989,Z2989⟩⟩,⟨⟨Z894,Z4436,Z894,Z894⟩,⟨Z1756,(R Z5548 u60 60),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6216,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3158,Z7223,Z3158,Z3158⟩⟩,⟨⟨Z1136,Z4596,Z1136,Z1136⟩,⟨Z1924,(R Z5645 u112 112),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3413,Z7516,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R Z7640 u24 24),(R u65 Z129 65)⟩,⟨Z1369,(R (R (R Z5370 u60 60) u84 84) u96 96),Z1369,Z1369⟩,⟨Z2157,(R Z5776 u60 60),Z2157,Z2157⟩,⟨Z2878,(R Z6864 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z501 76),(R Z4276 u84 84),(R Z7778 u108 108),(R u76 Z501 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5466,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2334 45),Z5996,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3020 u60 60),(R Z7101 u7 7),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,Z4492,Z936,Z936⟩,⟨Z1815,(R (R Z5578 u60 60) u112 112),Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z6288,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3229,Z7312,Z3229,Z3229⟩⟩,⟨⟨Z1177,Z4651,Z1177,Z1177⟩,⟨Z1960,Z5666,Z1960,Z1960⟩,⟨Z2762,Z6620,Z2762,Z2762⟩,⟨Z3498,Z7543,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R Z7556 u64 64),(R u1 Z5 1)⟩,⟨Z1182,(R Z4662 u60 60),Z1182,Z1182⟩,⟨Z1966,Z5676,Z1966,Z1966⟩,⟨Z2770,(R Z6640 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z148 8),Z3762,(R Z7647 u24 24),(R u8 Z148 8)⟩,⟨Z1382,(R (R Z5377 u84 84) u112 112),Z1382,Z1382⟩,⟨Z2179,(R Z5782 u112 112),Z2179,Z2179⟩,⟨Z2883,(R Z6873 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z512,(R Z4288 u84 84),(R Z7797 u108 108),Z512⟩,⟨(R u29 Z1555 29),(R Z5476 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6012,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3029,(R (R Z7107 u7 7) u24 24),Z3029,Z3029⟩⟩,⟨⟨Z962,Z4507,Z962,Z962⟩,⟨Z1821,Z5583,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z6404 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3244,(R Z7325 u108 108),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,Z7578,(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4696 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R Z5712 u96 96) u112 112),(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨Z2786,(R Z6700 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z250 8),Z3814,(R (R Z7670 u24 24) u108 108),(R u8 Z250 8)⟩,⟨Z1408,(R (R Z5405 u60 60) u84 84),Z1408,Z1408⟩,⟨Z2209,(R Z5811 u60 60),Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R Z6979 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4322,(R Z7850 u64 64),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5503 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),Z6088,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3048,(R Z7128 u7 7),Z3048,Z3048⟩⟩,⟨⟨Z1004,(R Z4538 u96 96),Z1004,Z1004⟩,⟨Z1837,(R (R Z5605 u60 60) u96 96),Z1837,Z1837⟩,⟨Z2644,(R (R Z6468 u24 24) u108 108),Z2644,Z2644⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7341 u24 24),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7598 u108 108),(R u1 Z45 1)⟩,⟨Z1323,(R Z4723 u60 60),Z1323,Z1323⟩,⟨(R u8 Z2050 8),(R Z5736 u96 96),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2828,(R Z6818 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z366 8),Z3856,(R Z7711 u64 64),(R u8 Z366 8)⟩,⟨(R u29 Z1468 29),Z5427,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,(R Z5850 u60 60),Z2244,Z2244⟩,⟨Z2973,(R (R Z7056 u7 7) u24 24),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R Z4410 u60 60),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨Z1733,(R Z5529 u60 60),Z1733,Z1733⟩,⟨(R u113 Z2517 113),(R Z6164 u7 7),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3101 u108 108),(R Z7165 u7 7),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z1117 u24 24),Z4561,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5633 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2676 u84 84),(R Z6532 u64 64),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3339,Z7497,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R Z7617 u64 64) u108 108),(R u1 Z102 1)⟩,⟨Z1351,(R (R Z5347 u84 84) u112 112),Z1351,Z1351⟩,⟨Z2136,(R Z5752 u96 96),Z2136,Z2136⟩,⟨Z2867,Z6842,Z2867,Z2867⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3884,(R Z7747 u64 64),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5447,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2318 109),(R (R Z5867 u60 60) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,(R Z7087 u7 7),Z2995,Z2995⟩⟩,⟨⟨Z906,(R Z4452 u112 112),Z906,Z906⟩,⟨Z1763,Z5558,Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z6244,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3182 u64 64),(R (R Z7237 u24 24) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1143,Z4605,Z1143,Z1143⟩,⟨Z1937,(R Z5650 u60 60),Z1937,Z1937⟩,⟨Z2743,Z6580,Z2743,Z2743⟩,⟨Z3460,(R Z7524 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R Z7565 u64 64),(R u1 Z10 1)⟩,⟨Z1187,Z4668,Z1187,Z1187⟩,⟨Z1971,Z5689,Z1971,Z1971⟩,⟨Z2774,(R (R Z6652 u64 64) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z176 76),Z3767,(R Z7654 u24 24),(R u76 Z176 76)⟩,⟨Z1390,(R Z5381 u84 84),Z1390,Z1390⟩,⟨(R Z2184 u108 108),(R Z5799 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2887,(R Z6882 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4296 u84 84) u112 112),(R Z7807 u64 64),(R Z536 u12 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5491 u60 60),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2420 109),(R Z6028 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3033,(R (R (R Z7111 u7 7) u24 24) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R Z983 u84 84),(R Z4515 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,(R Z5587 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6420,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3255,Z7329,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7584,(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R Z4703 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z5716 u96 96),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u39 Z2795 39),(R (R Z6736 u7 7) u24 24),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u78 Z281 78),Z3826,(R Z7679 u24 24),(R u78 Z281 78)⟩,⟨Z1412,(R (R Z5410 u84 84) u112 112),Z1412,Z1412⟩,⟨Z2230,(R Z5815 u60 60),Z2230,Z2230⟩,⟨Z2952,(R Z7017 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z605 76),(R Z4350 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6108 u7 7),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3079,(R (R Z7138 u7 7) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4542 u60 60) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5610,Z1847,Z1847⟩,⟨Z2651,(R Z6484 u24 24),Z2651,Z2651⟩,⟨Z3317,(R Z7369 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7602,(R u65 Z65 65)⟩,⟨Z1332,Z4731,Z1332,Z1332⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5740 u60 60) u96 96),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R Z2836 u103 103),(R Z6823 u24 24),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24),Z3868,Z7720,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z5432 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2264 u12 12),(R (R Z5854 u60 60) u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2979,(R Z7060 u7 7),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4420,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R Z5536 u96 96),Z1737,Z1737⟩,⟨Z2522,(R Z6188 u24 24),Z2522,Z2522⟩,⟨Z3105,Z7202,Z3105,Z3105⟩⟩,⟨⟨Z1122,(R Z4572 u112 112),Z1122,Z1122⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5637,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2680 u84 84),Z6540,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3355,(R Z7504 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3730,(R Z7631 u64 64),(R u65 Z116 65)⟩,⟨Z1356,(R (R Z5358 u84 84) u112 112),Z1356,Z1356⟩,⟨Z2146,(R Z5758 u60 60),Z2146,Z2146⟩,⟨Z2871,Z6850,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z491 78),(R Z4254 u84 84),(R Z7758 u64 64),(R u78 Z491 78)⟩,⟨(R u29 Z1504 29),(R Z5457 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),(R Z5960 u7 7),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7093 u7 7),Z2999,Z2999⟩⟩,⟨⟨Z927,Z4468,Z927,Z927⟩,⟨Z1789,Z5570,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6260,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3200,(R Z7247 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z1147,(R Z4611 u60 60),Z1147,Z1147⟩,⟨Z1945,(R Z5656 u96 96),Z1945,Z1945⟩,⟨Z2751,Z6596,Z2751,Z2751⟩,⟨Z3465,(R Z7532 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z7570 u24 24),(R u1 Z18 1)⟩,⟨Z1196,Z4679,Z1196,Z1196⟩,⟨Z1975,(R (R Z5699 u60 60) u112 112),Z1975,Z1975⟩,⟨Z2778,Z6668,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R Z7658 u24 24),(R u1 Z201 1)⟩,⟨Z1396,(R Z5388 u84 84),Z1396,Z1396⟩,⟨(R Z2188 u108 108),Z5803,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2891,(R Z6947 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4302 u60 60) u84 84),(R (R Z7826 u64 64) u108 108),(R u76 Z547 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5495,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6056 u24 24),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3038,(R (R Z7116 u7 7) u24 24),Z3038,Z3038⟩⟩,⟨⟨Z988,(R Z4520 u96 96),Z988,Z988⟩,⟨Z1829,Z5594,Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3261,(R Z7333 u24 24),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7589,(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z4707 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z5721 u96 96),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2802,Z6795,Z2802,Z2802⟩⟩,⟨⟨(R u78 Z291 78),Z3842,Z7688,(R u78 Z291 78)⟩,⟨Z1418,(R (R Z5415 u60 60) u84 84),Z1418,Z1418⟩,⟨Z2234,Z5842,Z2234,Z2234⟩,⟨Z2964,(R Z7039 u7 7),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4362,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5516 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6128 u7 7),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3085,(R Z7143 u7 7),Z3085,Z3085⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4546 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5615,Z1854,Z1854⟩,⟨Z2659,Z6500,Z2659,Z2659⟩,⟨Z3322,Z7390,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z7606,(R u65 Z69 65)⟩,⟨Z1342,(R (R Z5322 u84 84) u112 112),Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z6829,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z7729 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5437,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z5858,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,(R Z7064 u7 7),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4430,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,(R Z5540 u96 96),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z6204,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7218,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1133,Z4584,Z1133,Z1133⟩,⟨(R u109 Z1906 109),Z5641,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3392,(R Z7509 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R (R Z7636 u24 24) u108 108),(R u65 Z126 65)⟩,⟨Z1360,(R (R Z5366 u84 84) u96 96),Z1360,Z1360⟩,⟨Z2152,(R Z5771 u60 60),Z2152,Z2152⟩,⟨Z2875,Z6857,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4266 u84 84),(R Z7769 u108 108),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1531 93),(R (R Z5461 u60 60) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),(R Z5984 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3016,(R Z7098 u7 7),Z3016,Z3016⟩⟩,⟨⟨(R Z933 u84 84),Z4486,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1812 u103 103),Z5575,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3208,Z7285,Z3208,Z3208⟩⟩,⟨⟨(R (R Z1172 u7 7) u24 24),Z4618,(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z1954,(R (R Z5660 u60 60) u96 96),Z1954,Z1954⟩,⟨Z2756,Z6608,Z2756,Z2756⟩,⟨Z3493,Z7540,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R Z7574 u24 24),(R u65 Z22 65)⟩,⟨Z1200,Z4688,Z1200,Z1200⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5705 u60 60),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2782,Z6684,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7664 u24 24),(R u65 Z232 65)⟩,⟨Z1404,(R (R Z5400 u60 60) u84 84),Z1404,Z1404⟩,⟨Z2198,(R Z5807 u112 112),Z2198,Z2198⟩,⟨(R u113 Z2921 113),(R Z6971 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4310 u84 84),Z7844,(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5499 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2490 49),Z6072,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3044,(R Z7120 u7 7),Z3044,Z3044⟩⟩,⟨⟨Z997,(R Z4532 u96 96),Z997,Z997⟩,⟨Z1833,(R Z5601 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z6452 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3295,(R Z7337 u24 24),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7593,(R u1 Z40 1)⟩,⟨Z1307,Z4715,Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R Z5732 u96 96),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2817,(R Z6806 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3850,(R Z7696 u64 64),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1443,Z5419,Z1443,Z1443⟩,⟨(R Z2238 u108 108),(R Z5846 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2968 u60 60),(R Z7045 u7 7),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4380 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1712,Z5520,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z6148 u7 7),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3093,(R Z7148 u7 7),Z3093,Z3093⟩⟩,⟨⟨Z1095,(R Z4551 u96 96),Z1095,Z1095⟩,⟨Z1863,(R Z5620 u112 112),Z1863,Z1863⟩,⟨Z2666,Z6516,Z2666,Z2666⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7610,Z88⟩,⟨Z1347,(R Z5330 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2116 109),(R Z5748 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R Z6838 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3880,Z7735,(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R (R Z5863 u60 60) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R (R Z7083 u7 7) u24 24),Z2990,Z2990⟩⟩,⟨⟨Z895,Z4442,Z895,Z895⟩,⟨Z1759,Z5552,Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z6220,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3176,(R Z7227 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z1137,Z4599,Z1137,Z1137⟩,⟨Z1928,(R Z5646 u112 112),Z1928,Z1928⟩,⟨Z2731,(R Z6567 u64 64),Z2731,Z2731⟩,⟨Z3417,Z7519,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7641 u24 24),(R u65 Z130 65)⟩,⟨Z1370,(R (R Z5371 u84 84) u96 96),Z1370,Z1370⟩,⟨Z2158,Z5778,Z2158,Z2158⟩,⟨Z2879,(R Z6865 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z502 78),(R Z4277 u84 84),(R (R Z7781 u64 64) u108 108),(R u78 Z502 78)⟩,⟨(R u93 Z1535 93),(R Z5468 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z6000,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3021 u60 60),(R Z7102 u7 7),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z941,(R Z4496 u112 112),Z941,Z941⟩,⟨(R Z1817 u103 103),(R Z5579 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6292 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7320 u24 24),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1178,Z4652,Z1178,Z1178⟩,⟨Z1961,(R Z5667 u112 112),Z1961,Z1961⟩,⟨Z2763,Z6624,Z2763,Z2763⟩,⟨Z3500,Z7544,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3528,Z7559,(R u1 Z6 1)⟩,⟨Z1183,(R Z4663 u60 60),Z1183,Z1183⟩,⟨Z1967,(R Z5677 u60 60),Z1967,Z1967⟩,⟨Z2771,(R Z6644 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z153 8),Z3763,(R (R Z7651 u24 24) u64 64),(R u8 Z153 8)⟩,⟨Z1383,(R Z5378 u84 84),Z1383,Z1383⟩,⟨Z2180,Z5784,Z2180,Z2180⟩,⟨Z2884,Z6876,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z525 15),(R Z4289 u84 84),(R Z7800 u108 108),(R u15 Z525 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5478 u60 60),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2363 109),Z6016,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3030,(R (R Z7108 u7 7) u24 24),Z3030,Z3030⟩⟩,⟨⟨Z979,Z4511,Z979,Z979⟩,⟨Z1822,(R Z5584 u60 60),Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6408,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3245,Z7326,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7579,(R u65 Z27 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z4698 u60 60) u112 112),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2030,(R Z5713 u96 96),Z2030,Z2030⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z259 8),Z3816,(R (R Z7671 u24 24) u108 108),(R u8 Z259 8)⟩,⟨Z1409,(R Z5407 u84 84),Z1409,Z1409⟩,⟨(R Z2210 u47 47),Z5812,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u113 Z2939 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4326 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5504,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6092,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3049,(R Z7129 u7 7),Z3049,Z3049⟩⟩,⟨⟨Z1005,(R Z4539 u96 96),Z1005,Z1005⟩,⟨Z1838,(R Z5606 u96 96),Z1838,Z1838⟩,⟨Z2647,(R Z6472 u24 24),Z2647,Z2647⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7352 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7599,(R u65 Z62 65)⟩,⟨Z1327,(R Z4724 u60 60),Z1327,Z1327⟩,⟨Z2068,(R Z5737 u96 96),Z2068,Z2068⟩,⟨Z2831,(R Z6819 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),Z3857,(R Z7712 u108 108),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R Z5428 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,(R Z5851 u60 60),Z2247,Z2247⟩,⟨Z2975,(R Z7057 u7 7),Z2975,Z2975⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4414,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨Z1734,Z5530,Z1734,Z1734⟩,⟨(R u113 Z2518 113),(R (R Z6168 u7 7) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3102 u108 108),(R (R Z7171 u7 7) u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z1118 u24 24),Z4564,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),Z5634,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2677 u84 84),Z6535,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3341,(R Z7500 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,(R Z7622 u64 64),(R u1 Z103 1)⟩,⟨Z1353,(R Z5348 u84 84),Z1353,Z1353⟩,⟨Z2138,Z5754,Z2138,Z2138⟩,⟨Z2868,(R Z6847 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3885,(R Z7748 u108 108),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1500,Z5452,Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R Z5868 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,(R (R Z7088 u7 7) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z907,Z4456,Z907,Z907⟩,⟨Z1765,(R Z5567 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z6248 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3183,Z7239,Z3183,Z3183⟩⟩,⟨⟨Z1144,Z4606,Z1144,Z1144⟩,⟨Z1940,Z5652,Z1940,Z1940⟩,⟨Z2748,Z6584,Z2748,Z2748⟩,⟨Z3462,Z7525,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,(R Z7567 u24 24),(R u1 Z11 1)⟩,⟨Z1191,Z4670,Z1191,Z1191⟩,⟨Z1972,Z5691,Z1972,Z1972⟩,⟨Z2775,Z6656,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z182 76),Z3769,(R Z7655 u24 24),(R u76 Z182 76)⟩,⟨Z1391,(R Z5383 u84 84),Z1391,Z1391⟩,⟨(R Z2185 u108 108),Z5800,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2888,(R Z6887 u7 7),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z541 76),(R Z4297 u84 84),Z7810,(R u76 Z541 76)⟩,⟨(R u29 Z1566 29),Z5492,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6032 u7 7),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3034,(R (R Z7112 u7 7) u24 24),Z3034,Z3034⟩⟩,⟨⟨(R Z984 u84 84),(R Z4516 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,Z5588,Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R Z6424 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3258,Z7330,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7585,(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R Z4704 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2036 39),(R Z5718 u96 96),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2796,(R Z6778 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z282 78),Z3827,(R Z7680 u24 24),(R u78 Z282 78)⟩,⟨Z1413,(R (R Z5411 u84 84) u112 112),Z1413,Z1413⟩,⟨Z2231,Z5816,Z2231,Z2231⟩,⟨Z2953,Z7029,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4351 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6115 u7 7),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3080,(R Z7139 u7 7),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4543 u60 60) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z5612 u112 112),Z1848,Z1848⟩,⟨(R Z2652 u60 60),(R Z6488 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3318,(R Z7370 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,Z7603,(R u65 Z66 65)⟩,⟨Z1335,(R Z5317 u84 84),Z1335,Z1335⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5741 u96 96),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R Z2837 u103 103),(R Z6824 u24 24),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3873,(R Z7722 u64 64),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5433,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5855 u112 112),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2983,(R (R Z7061 u7 7) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4422,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,(R (R Z5537 u96 96) u112 112),Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z6192,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7207,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1124,Z4575,Z1124,Z1124⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5638 u112 112),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2681,(R Z6543 u108 108),Z2681,Z2681⟩,⟨Z3357,(R (R Z7505 u24 24) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3732,(R Z7633 u24 24),(R u65 Z117 65)⟩,⟨Z1357,(R Z5359 u84 84),Z1357,Z1357⟩,⟨Z2149,Z5768,Z2149,Z2149⟩,⟨Z2872,Z6851,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z492 78),(R Z4258 u84 84),Z7761,(R u78 Z492 78)⟩,⟨(R u29 Z1505 29),(R Z5458 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5964,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R (R Z7094 u7 7) u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z930 u84 84),(R Z4470 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1799,Z5571,Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6264,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3205,(R Z7271 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z1148,Z4614,Z1148,Z1148⟩,⟨Z1946,(R Z5657 u96 96),Z1946,Z1946⟩,⟨Z2752,(R Z6600 u64 64),Z2752,Z2752⟩,⟨Z3467,Z7533,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7571 u24 24) u108 108),(R u65 Z19 65)⟩,⟨Z1197,Z4680,Z1197,Z1197⟩,⟨Z1976,(R Z5700 u112 112),Z1976,Z1976⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R (R Z7659 u24 24) u64 64),(R u65 Z221 65)⟩,⟨Z1400,(R Z5389 u84 84),Z1400,Z1400⟩,⟨Z2189,(R Z5804 u60 60),Z2189,Z2189⟩,⟨Z2892,Z6951,Z2892,Z2892⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4303 u60 60) u84 84),(R (R Z7829 u64 64) u108 108),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),(R Z5496 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6060,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3041,(R (R (R Z7117 u7 7) u24 24) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z991,(R Z4526 u96 96),Z991,Z991⟩,⟨Z1830,Z5596,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3263,(R Z7334 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7590 u108 108),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R Z4708 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R (R Z5722 u60 60) u96 96),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u39 Z2807 39),Z6798,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u78 Z293 78),Z3843,(R Z7690 u108 108),(R u78 Z293 78)⟩,⟨Z1424,(R (R Z5416 u60 60) u84 84),Z1424,Z1424⟩,⟨Z2235,(R Z5843 u112 112),Z2235,Z2235⟩,⟨Z2965,(R Z7040 u7 7),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4363,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5517,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6132 u7 7),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3087,(R (R Z7144 u7 7) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4547 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5616,Z1856,Z1856⟩,⟨Z2660,Z6504,Z2660,Z2660⟩,⟨Z3324,(R Z7489 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7607,(R u65 Z70 65)⟩,⟨Z1343,(R (R Z5324 u60 60) u84 84),Z1343,Z1343⟩,⟨(R u45 Z2089 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2841,Z6830,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R Z7731 u64 64),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),(R Z5438 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),Z5859,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R Z7065 u7 7),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z5541 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2527 49),(R Z6208 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7219,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1134,Z4594,Z1134,Z1134⟩,⟨(R u109 Z1917 109),(R Z5643 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z6556,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3393,(R (R Z7511 u24 24) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R Z7637 u24 24),(R u65 Z127 65)⟩,⟨Z1366,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1366,Z1366⟩,⟨Z2153,Z5772,Z2153,Z2153⟩,⟨Z2876,(R Z6862 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4270 u84 84) u96 96),(R Z7775 u64 64),(R u76 Z499 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5462 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2331 45),Z5988,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R Z7099 u7 7),Z3017,Z3017⟩⟩,⟨⟨Z934,Z4487,Z934,Z934⟩,⟨(R Z1813 u103 103),Z5576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z6280,Z2575,Z2575⟩,⟨Z3209,Z7307,Z3209,Z3209⟩⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z4619,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z1956,(R Z5661 u96 96),Z1956,Z1956⟩,⟨Z2757,Z6612,Z2757,Z2757⟩,⟨Z3495,Z7541,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7575 u24 24),(R u65 Z23 65)⟩,⟨Z1231,Z4692,Z1231,Z1231⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R Z5708 u96 96),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2783,(R Z6688 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R (R Z7666 u24 24) u64 64),(R u65 Z233 65)⟩,⟨Z1405,(R Z5401 u84 84),Z1405,Z1405⟩,⟨Z2199,(R (R Z5808 u60 60) u112 112),Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R Z6972 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4312 u84 84),Z7846,(R u76 Z593 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5500 u60 60) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),(R Z6076 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3045,(R (R Z7121 u7 7) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z998,(R (R Z4534 u96 96) u112 112),Z998,Z998⟩,⟨Z1834,(R Z5602 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z6456 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3301,(R Z7338 u24 24),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7595,(R u1 Z41 1)⟩,⟨Z1316,Z4716,Z1316,Z1316⟩,⟨(R u8 Z2046 8),(R (R Z5733 u96 96) u112 112),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2818,Z6807,Z2818,Z2818⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3852,Z7699,(R (R Z349 u72 72) u103 103)⟩,⟨(R u76 Z1449 76),(R Z5420 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2239 u108 108),(R Z5847 u60 60),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2969 u60 60),(R (R Z7052 u7 7) u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4386,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨Z1723,(R Z5521 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z6152 u7 7),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3096,(R Z7149 u7 7),Z3096,Z3096⟩⟩,⟨⟨Z1101,(R Z4552 u96 96),Z1101,Z1101⟩,⟨(R Z1865 u108 108),Z5621,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2668,Z6520,Z2668,Z2668⟩,⟨Z3331,Z7493,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R Z7611 u64 64),(R u1 Z90 1)⟩,⟨Z1348,(R Z5338 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R Z5749 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6839,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3881,(R Z7740 u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1493 93),(R Z5443 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z5864 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R Z7084 u7 7),Z2991,Z2991⟩⟩,⟨⟨Z897,Z4444,Z897,Z897⟩,⟨Z1760,Z5555,Z1760,Z1760⟩,⟨(R u49 Z2531 49),Z6224,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3179 u64 64),(R Z7229 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1138,Z4600,Z1138,Z1138⟩,⟨Z1930,(R Z5647 u60 60),Z1930,Z1930⟩,⟨Z2734,(R Z6568 u64 64),Z2734,Z2734⟩,⟨Z3422,(R Z7521 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R (R Z7642 u24 24) u64 64),Z139⟩,⟨Z1376,(R Z5373 u84 84),Z1376,Z1376⟩,⟨Z2159,(R Z5779 u112 112),Z2159,Z2159⟩,⟨Z2880,(R Z6866 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z503 78),(R Z4278 u84 84),Z7789,(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5471,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2337 45),(R Z6003 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3023 u60 60),(R Z7103 u7 7),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z945,Z4499,Z945,Z945⟩,⟨Z1818,(R Z5580 u112 112),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6356 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7322,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1179,(R Z4655 u112 112),Z1179,Z1179⟩,⟨Z1962,(R Z5669 u60 60),Z1962,Z1962⟩,⟨Z2764,(R Z6628 u64 64),Z2764,Z2764⟩,⟨Z3503,(R Z7545 u64 64),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7560 u64 64),(R u1 Z8 1)⟩,⟨Z1184,(R Z4664 u60 60),Z1184,Z1184⟩,⟨Z1968,Z5678,Z1968,Z1968⟩,⟨Z2772,(R Z6648 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z160 8),Z3764,(R Z7652 u24 24),(R u8 Z160 8)⟩,⟨Z1386,(R (R Z5379 u60 60) u84 84),Z1386,Z1386⟩,⟨Z2182,Z5796,Z2182,Z2182⟩,⟨Z2885,(R Z6877 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z530 15),(R Z4292 u84 84),(R Z7801 u108 108),(R u15 Z530 15)⟩,⟨(R u29 Z1557 29),Z5479,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6020,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3031,(R (R Z7109 u7 7) u24 24),Z3031,Z3031⟩⟩,⟨⟨Z980,Z4512,Z980,Z980⟩,⟨Z1823,(R Z5585 u60 60),Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3246,Z7327,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7580,(R u65 Z28 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4699 u60 60) u112 112),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z2032 39),(R (R Z5714 u60 60) u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2792,(R Z6719 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z263 8),Z3818,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u8 Z263 8)⟩,⟨Z1410,(R (R Z5408 u84 84) u112 112),Z1410,Z1410⟩,⟨(R Z2215 u47 47),Z5813,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2942,Z6989,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4328 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5505,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),Z6096,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3050,(R (R Z7136 u7 7) u64 64),Z3050,Z3050⟩⟩,⟨⟨Z1009,(R Z4540 u96 96),Z1009,Z1009⟩,⟨Z1840,(R Z5607 u96 96),Z1840,Z1840⟩,⟨(R Z2649 u60 60),(R Z6476 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7361 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7600,(R u65 Z63 65)⟩,⟨Z1328,(R Z4727 u60 60),Z1328,Z1328⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5738 u96 96) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R Z2834 u103 103),(R Z6821 u24 24),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z3861,(R Z7715 u108 108),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨(R u29 Z1474 29),Z5429,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,Z5852,Z2253,Z2253⟩,⟨Z2976,(R Z7058 u7 7),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5533 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6172,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3103 u108 108),Z7175,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z1119 u24 24),Z4565,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5635 u60 60),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2678 u84 84),Z6536,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3351,(R Z7501 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,Z7625,(R u1 Z104 1)⟩,⟨Z1354,(R (R Z5352 u84 84) u96 96),Z1354,Z1354⟩,⟨Z2140,Z5755,Z2140,Z2140⟩,⟨Z2869,Z6848,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z488 76),(R Z3930 u96 96),(R Z7749 u108 108),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),(R Z5454 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5871,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R Z7089 u7 7),Z2997,Z2997⟩⟩,⟨⟨Z908,(R Z4458 u60 60),Z908,Z908⟩,⟨(R u39 Z1770 39),Z5568,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z6252,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3195,Z7240,Z3195,Z3195⟩⟩,⟨⟨Z1145,Z4607,Z1145,Z1145⟩,⟨Z1941,(R Z5653 u96 96),Z1941,Z1941⟩,⟨Z2749,Z6588,Z2749,Z2749⟩,⟨Z3463,(R Z7530 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R Z7568 u24 24),(R u1 Z15 1)⟩,⟨Z1193,Z4672,Z1193,Z1193⟩,⟨Z1973,Z5694,Z1973,Z1973⟩,⟨Z2776,Z6660,Z2776,Z2776⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3771,(R Z7656 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,(R Z5386 u84 84),Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z5801,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2889,(R (R Z6889 u7 7) u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u76 Z542 76),(R Z4299 u84 84),(R Z7816 u64 64),(R u76 Z542 76)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5493,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2446,Z6036,Z2446,Z2446⟩,⟨Z3035,(R (R Z7113 u7 7) u24 24),Z3035,Z3035⟩⟩,⟨⟨(R Z985 u84 84),(R Z4518 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,Z5589,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6428,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3259,(R Z7331 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R Z7587 u64 64),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R Z4705 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z5719 u96 96),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u39 Z2797 39),Z6793,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z283,Z3829,(R (R Z7681 u24 24) u64 64),Z283⟩,⟨Z1414,(R (R Z5412 u60 60) u84 84),Z1414,Z1414⟩,⟨Z2232,(R Z5840 u60 60),Z2232,Z2232⟩,⟨Z2956,(R Z7030 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4352 u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6120 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3082,(R Z7140 u7 7),Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4544 u60 60) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5613,Z1850,Z1850⟩,⟨(R Z2653 u60 60),(R (R Z6492 u24 24) u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3319,(R Z7376 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7604 u64 64),(R u65 Z67 65)⟩,⟨Z1337,(R Z5318 u84 84),Z1337,Z1337⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5742 u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R Z2838 u103 103),(R Z6826 u24 24),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,Z7725,(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5856 u112 112),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2984,(R Z7062 u7 7),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4426 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R Z5538 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z6196,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7215 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1127,(R Z4579 u60 60),Z1127,Z1127⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5639,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2682 49),(R Z6544 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3359,(R Z7506 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7634 u24 24),(R u65 Z118 65)⟩,⟨Z1358,(R (R Z5360 u60 60) u84 84),Z1358,Z1358⟩,⟨Z2150,(R Z5769 u112 112),Z2150,Z2150⟩,⟨Z2873,(R Z6855 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4262 u84 84),(R Z7762 u64 64),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1507 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5968,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3012,(R (R Z7095 u7 7) u24 24),Z3012,Z3012⟩⟩,⟨⟨(R Z931 u84 84),(R Z4472 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1800,Z5573,Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R Z6268 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3206,(R Z7273 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1169 u7 7) u24 24),Z4615,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨Z1948,(R (R Z5658 u96 96) u112 112),Z1948,Z1948⟩,⟨Z2754,(R Z6603 u108 108),Z2754,Z2754⟩,⟨Z3488,(R Z7538 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7572 u24 24),(R u65 Z20 65)⟩,⟨Z1198,(R Z4683 u60 60),Z1198,Z1198⟩,⟨(R u39 Z1983 39),(R Z5701 u112 112),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,Z6676,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R (R Z7660 u24 24) u108 108),(R u65 Z226 65)⟩,⟨Z1401,(R Z5397 u84 84),Z1401,Z1401⟩,⟨Z2191,Z5805,Z2191,Z2191⟩,⟨Z2893,(R Z6959 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z554,(R (R Z4304 u60 60) u84 84),(R (R Z7831 u64 64) u108 108),Z554⟩,⟨(R u93 Z1592 93),Z5497,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6064,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3042,(R Z7118 u7 7),Z3042,Z3042⟩⟩,⟨⟨Z992,(R Z4527 u96 96),Z992,Z992⟩,⟨Z1831,(R Z5598 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3291,(R Z7335 u24 24),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7591,(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),(R Z4711 u60 60),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2043 8),(R Z5723 u96 96),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2809,Z6800,Z2809,Z2809⟩⟩,⟨⟨(R Z296 u72 72),Z3847,Z7691,(R Z296 u72 72)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5417 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2236 u108 108),(R (R Z5844 u60 60) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2966,(R (R Z7041 u7 7) u24 24),Z2966,Z2966⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4370,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5518 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6136 u7 7),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3089,(R (R Z7145 u7 7) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4548 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z5618,Z1857,Z1857⟩,⟨Z2662,(R Z6508 u108 108),Z2662,Z2662⟩,⟨Z3325,Z7490,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7608,(R u65 Z71 65)⟩,⟨Z1344,(R Z5325 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R (R Z5746 u96 96) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6833,Z2843,Z2843⟩⟩,⟨⟨(R Z455 u77 77),Z3878,Z7733,(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R Z5860 u60 60),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2988,(R Z7066 u7 7),Z2988,Z2988⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨Z1755,Z5545,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6212,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7221,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1135,Z4595,Z1135,Z1135⟩,⟨(R Z1920 u103 103),(R (R Z5644 u60 60) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6560,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3395,Z7514,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7638 u24 24),(R u65 Z128 65)⟩,⟨Z1368,(R (R Z5369 u84 84) u96 96),Z1368,Z1368⟩,⟨Z2156,Z5773,Z2156,Z2156⟩,⟨Z2877,(R Z6863 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4272 u84 84) u96 96),(R Z7776 u108 108),(R u76 Z500 76)⟩,⟨(R u93 Z1533 93),(R Z5463 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z5992,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R (R Z7100 u7 7) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z935 u84 84),Z4488,(R Z935 u84 84),(R Z935 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5577 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),Z6284,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3211,(R Z7308 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1175,Z4620,Z1175,Z1175⟩,⟨Z1957,(R Z5662 u96 96),Z1957,Z1957⟩,⟨Z2759,Z6616,Z2759,Z2759⟩,⟨Z3496,Z7542,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,(R Z7576 u24 24),(R u65 Z24 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4694 u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),(R Z5710 u96 96),(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2784,Z6692,Z2784,Z2784⟩⟩,⟨⟨(R Z244 u77 77),Z3811,(R (R Z7667 u24 24) u108 108),(R Z244 u77 77)⟩,⟨Z1406,(R Z5402 u84 84),Z1406,Z1406⟩,⟨Z2204,(R Z5809 u112 112),Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4318,(R Z7847 u64 64),(R u76 Z594 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5501 u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z6080,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3046,(R Z7125 u7 7),Z3046,Z3046⟩⟩,⟨⟨Z999,(R (R Z4535 u96 96) u112 112),Z999,Z999⟩,⟨Z1835,(R (R Z5603 u96 96) u112 112),Z1835,Z1835⟩,⟨Z2628,(R Z6460 u24 24),Z2628,Z2628⟩,⟨(R Z3311 u112 112),(R Z7339 u24 24),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7596 u64 64),(R u1 Z42 1)⟩,⟨Z1321,Z4719,Z1321,Z1321⟩,⟨(R u8 Z2048 8),(R Z5734 u96 96),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2820,Z6812,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3854,Z7702,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1455 76),Z5424,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2240 u108 108),Z5848,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2970 u60 60),(R Z7054 u7 7),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R Z4402 u112 112),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨Z1729,Z5525,Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R Z6156 u7 7),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3099 u108 108),(R (R Z7151 u7 7) u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z1114,Z4555,Z1114,Z1114⟩,⟨(R Z1866 u108 108),(R Z5622 u60 60),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2671,Z6524,Z2671,Z2671⟩,⟨Z3333,(R Z7494 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R Z7612 u108 108),(R u1 Z91 1)⟩,⟨Z1349,(R Z5342 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z5750 u60 60) u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6840,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3882,(R Z7741 u108 108),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1495 93),Z5444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z5865 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2993,(R Z7085 u7 7),Z2993,Z2993⟩⟩,⟨⟨Z904,(R Z4450 u112 112),Z904,Z904⟩,⟨Z1761,(R Z5556 u60 60),Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z6228,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3180 u64 64),(R Z7230 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1140,(R Z4603 u112 112),Z1140,Z1140⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨Z2736,Z6572,Z2736,Z2736⟩,⟨Z3427,Z7522,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7643 u24 24),Z141⟩,⟨Z1380,(R Z5375 u84 84),Z1380,Z1380⟩,⟨Z2170,(R (R Z5780 u60 60) u112 112),Z2170,Z2170⟩,⟨Z2881,(R Z6867 u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z504 78),(R Z4280 u84 84),(R Z7790 u64 64),(R u78 Z504 78)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z6004 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3026,(R Z7105 u7 7),Z3026,Z3026⟩⟩,⟨⟨Z959,(R Z4503 u60 60),Z959,Z959⟩,⟨Z1819,(R Z5581 u60 60),Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z6372,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3237 u47 47),Z7323,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1180,(R Z4656 u112 112),Z1180,Z1180⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨Z2768,(R Z6632 u108 108),Z2768,Z2768⟩,⟨Z3505,(R Z7546 u108 108),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36985 ok36985)
