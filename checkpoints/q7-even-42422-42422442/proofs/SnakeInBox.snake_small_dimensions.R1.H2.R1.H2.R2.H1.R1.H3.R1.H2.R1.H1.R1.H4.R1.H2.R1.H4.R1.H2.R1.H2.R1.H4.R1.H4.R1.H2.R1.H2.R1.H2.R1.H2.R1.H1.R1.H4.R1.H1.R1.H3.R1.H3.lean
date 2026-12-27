import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s22477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201096216) (lf 57349) (lf 57349)) (node (lf 1368201) (lf 1130531059214909452) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 1098969576328790054) (lf 1663051) (lf 1663051)) (lf 13503584176538450182190)) (node (node (lf 9739988966106397196292) (lf 7527046280379342618640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1974417) (lf 1130534361642156102) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632852) (lf 1153055660595642472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372058511608756486326)) (node (node (lf 79724190736521) (lf 12080021534) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 8560181037701221892104) (lf 3825639449) (lf 3825639449)) (lf 1728715) (lf 3440927)) (node (node (lf 119307280507029) (lf 864791189650931766) (lf 119307280507029) (lf 119307280507029)) (node (lf 565315) (lf 9002893894868871446548) (lf 565315) (lf 565315)) (lf 6778560549) (lf 3359063))) (node (node (node (lf 1335435) (lf 819754099167117364) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1130494776001740822) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1153049060304551992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695761)) (node (node (lf 13490135177) (lf 105562780467216) (lf 13490135177) (lf 13490135177)) (node (lf 64325255864357) (lf 1130537662458789992) (lf 64325255864357) (lf 64325255864357)) (lf 135804250415303) (lf 2089211)) (node (node (lf 46732801122323) (lf 17046683678) (lf 46732801122323) (lf 46732801122323)) (node (lf 516147) (lf 1152999579327774732) (lf 516147) (lf 516147)) (lf 8523603999) (lf 3440941)) (node (node (lf 14765490324) (lf 12885590080) (lf 14765490324) (lf 14765490324)) (node (lf 1026930679425286276) (lf 8560117995003019984918) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449927751) (lf 3195235))) (node (node (node (lf 11074084997) (lf 1144024269602144328) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 140754334023716) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528134) (lf 140750642348100) (lf 130856783528134) (lf 130856783528134)) (lf 16443662547)) (node (node (lf 11610988683) (lf 83568521101336) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 5534662808028219293704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510288983) (lf 141304358904001)) (node (node (lf 84023517546404981246148614) (lf 8264961095818015064110) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575925) (lf 6789149494732342476814) (lf 4362575925) (lf 4362575925)) (lf 140752589668568) (lf 3350935)) (node (node (lf 1297071879068254224) (lf 117661435084876) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 40136939708425) (lf 1107967979624726550) (lf 40136939708425) (lf 40136939708425)) (lf 1908841) (lf 3359091))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 1130534360702631992) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 9076861042636729712710) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8523800679)) (node (node (lf 96216999387271) (lf 109961363914776) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968418967) (lf 7305658325498614562824) (lf 135801968418967) (lf 135801968418967)) (lf 119311374549144) (lf 3178761)) (node (node (lf 31337759301653) (lf 7527136372163099492404) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 8560262105793049591822) (lf 8523341871) (lf 8523341871)) (lf 1990891) (lf 3293511)) (node (node (lf 12148056197) (lf 1130494775062216712) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 891802891542118436) (lf 57730333745161) (lf 57730333745161)) (lf 1941613) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 107215269134366) (lf 548883) (lf 548883)) (node (lf 1515685) (lf 1130512367651176462) (lf 1515685) (lf 1515685)) (node (lf 1925323) (lf 8707746009480191049784) (lf 1925323) (lf 1925323)) (lf 140203907735727)) (node (node (lf 9740205143287027277830) (lf 6715425569931664982032) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 138003205521488) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1153055660864077932) (lf 65426915254343) (lf 65426915254343)) (lf 7986815065)) (node (node (lf 79724123619464) (lf 918839882200645662) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 1062924286098538504) (lf 12416639157) (lf 12416639157)) (lf 1810525) (lf 3195173)) (node (node (lf 119309428007061) (lf 105565330604086) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 1098959680724140052) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3359067))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1130531059885998102) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 9076897063737167347768) (lf 121509793800333) (lf 121509793800333)) (lf 1657386792527921232)) (node (node (lf 9597722763) (lf 8855355968876922372112) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1108015258624950299) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804116164759) (lf 14093884496544902529086)) (node (node (lf 99516071190675) (lf 7084369473998944649260) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558540946620442) (lf 1098955282677628940) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1827031) (lf 3457327)) (node (node (lf 6375596055) (lf 131954281152576) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 9076626829067826954262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 6912794663) (lf 3228009))) (node (node (node (lf 13221601413) (lf 13690830915) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 1130522264866586662) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130856783495310) (lf 9003074065242245660740) (lf 130856783495310) (lf 130856783495310)) (lf 9224480056519836713138)) (node (node (lf 11611021453) (lf 7527055291976643887128) (lf 11611021453) (lf 11611021453)) (node (lf 31339772698647) (lf 1152999579059339272) (lf 31339772698647) (lf 31339772698647)) (lf 53332287332425) (lf 141304291786944)) (node (node (lf 118207768879239) (lf 8855337970971087274030) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581245) (lf 8560117990604973473806) (lf 1581245) (lf 1581245)) (lf 827427) (lf 3473729)) (node (node (lf 319523) (lf 14362001492) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 8781695096670051434518) (lf 57730333745223) (lf 57730333745223)) (lf 13282160193960349040712) (lf 3424633))) (node (node (node (lf 11208302727) (lf 684626310210977808) (lf 11208302727) (lf 11208302727)) (node (lf 12953444525) (lf 1130512371275055172) (lf 12953444525) (lf 12953444525)) (node (lf 5839167571) (lf 1062977062656868432) (lf 5839167571) (lf 5839167571)) (lf 7986667575)) (node (node (lf 11745222791) (lf 9371864807339775852568) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 7969822176946659196936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761931) (lf 3293449)) (node (node (lf 48929945346057) (lf 105565196386356) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114341567) (lf 9003056021156922195982) (lf 17114341567) (lf 17114341567)) (lf 1990819) (lf 3375437)) (node (node (lf 10846928735012479320070) (lf 137997836746760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 1071946878650286116) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823949) (lf 107212048072720)))) (node (node (node (node (lf 1204357) (lf 123158389325854) (lf 1204357) (lf 1204357)) (node (lf 1908921) (lf 140754333843470) (lf 1908921) (lf 1908921)) (node (lf 59928820162635) (lf 972878680488017976) (lf 59928820162635) (lf 59928820162635)) (lf 17114718439)) (node (node (lf 110511187370119) (lf 7084369458605781860368) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 17181925456) (lf 12282388627) (lf 12282388627)) (lf 103367511432038939215151174) (lf 7852597305)) (node (node (lf 10134659219) (lf 13690830878) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 8707908112678497615880) (lf 12416639129) (lf 12416639129)) (lf 15101305037) (lf 3162407)) (node (node (lf 972878684850667668) (lf 12214501430) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 9002749780780306956310) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3318163))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 1130538756467507222) (lf 11611234445) (lf 11611234445)) (node (lf 1062962225558880396) (lf 7969885260326791331908) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952559)) (node (node (lf 909820592747806859) (lf 8265105194513416765456) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 140753327054956) (lf 134702591025317) (lf 134702591025317)) (lf 9076798002144061571270) (lf 141304358953199)) (node (node (lf 12147925125) (lf 112161729380396) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 9003074034455920082956) (lf 2056381) (lf 2056381)) (lf 6510288977) (lf 3408183)) (node (node (lf 6509813785) (lf 963880277192114248) (lf 6509813785) (lf 6509813785)) (node (lf 13490512007) (lf 9076680872263355498518) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3244399))) (node (node (node (lf 1105927) (lf 131948912214083) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 140754334040102) (lf 11745452199) (lf 11745452199)) (node (lf 44535388905489) (lf 1062958370958999622) (lf 44535388905489) (lf 44535388905489)) (lf 16443654372)) (node (node (lf 13758734477) (lf 7379508360984463310872) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 7231799291609604079624) (lf 65424633159703) (lf 65424633159703)) (lf 6510288921) (lf 3187075)) (node (node (lf 963853893275631750) (lf 117659421818926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592311) (lf 1153022669206519822) (lf 4362592311) (lf 4362592311)) (lf 1925349) (lf 3178821)) (node (node (lf 1400995) (lf 123159664394326) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 9076861016248450646038) (lf 57729796874309) (lf 57729796874309)) (lf 1080992019110461640) (lf 3219847))) (node (node (node (lf 13355835527) (lf 7379382255796850196496) (lf 13355835527) (lf 13355835527)) (node (lf 1974447) (lf 1098986069473263684) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 140753326932048) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 135805995245751)) (node (node (lf 1140973577) (lf 131951596797976) (lf 1140973577) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 1153022668803866632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007699) (lf 3375377)) (node (node (lf 31337759285257) (lf 112162266251316) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656622) (lf 9076897040647423164430) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7852597349) (lf 3490125)) (node (node (lf 12282290311) (lf 1130533257969762312) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 9076861023945032040484) (lf 128106595147913) (lf 128106595147913)) (lf 1080994218401956012) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 139651063988254) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1130522263658627092) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 140749837041720) (lf 59928551661581) (lf 59928551661581)) (lf 1974385)) (node (node (lf 110511187370117) (lf 9371765723749927010320) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638579237) (lf 1130538760896692312) (lf 31339638579237) (lf 31339638579237)) (lf 135804250415315) (lf 1693418338862694456)) (node (node (lf 14161207443) (lf 1144031961552699422) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 9003074032256896827400) (lf 12953526425) (lf 12953526425)) (lf 8523620447) (lf 3309863)) (node (node (lf 12684796045) (lf 9372026953419035902006) (lf 12684796045) (lf 12684796045)) (node (lf 112713432342661) (lf 9002758787979561713686) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3473761))) (node (node (node (lf 4630683653) (lf 1008916278633300040) (lf 4630683653) (lf 4630683653)) (node (lf 12684992653) (lf 1130522264732368932) (lf 12684992653) (lf 12684992653)) (node (lf 13624729743) (lf 1044942872669454404) (lf 13624729743) (lf 13624729743)) (lf 17248952553)) (node (node (lf 9887652990688889487364) (lf 139647641436176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702322458773) (lf 1130538762775740532) (lf 134702322458773) (lf 134702322458773)) (lf 1777753) (lf 9445881521099733975230)) (node (node (lf 47832447000599) (lf 131952938975276) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 675618014800035854) (lf 1466539) (lf 1466539)) (lf 1153045214564942040) (lf 3359035)) (node (node (lf 4362280977) (lf 123158724870216) (lf 4362280977) (lf 4362280977)) (node (lf 1646665) (lf 1153030366324899862) (lf 1646665) (lf 1646665)) (lf 16577781959) (lf 3408241))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 1130522266074546232) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 140750776565830) (lf 62128917192777) (lf 62128917192777)) (lf 16443539636)) (node (node (lf 25840603750411) (lf 7379517368183718068248) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107859607) (lf 9002686722688942260232) (lf 101717107859607) (lf 101717107859607)) (lf 119311441666201) (lf 3350935)) (node (node (lf 963870385950048390) (lf 7084369478396991160372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 1062927584633421838) (lf 4228309039) (lf 4228309039)) (lf 1925351) (lf 3162439)) (node (node (lf 10773348923200854310916) (lf 131956428636256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1153056754604359702) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 819734300642754576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974445) (lf 138001997496390) (lf 1974445) (lf 1974445)) (node (lf 48933972254741) (lf 9076897081329353392216) (lf 48933972254741) (lf 48933972254741)) (lf 1144050111280365750)) (node (node (lf 44531361882121) (lf 11677319198) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 8560172030501967134728) (lf 3825655861) (lf 3825655861)) (lf 1810635) (lf 3277077)) (node (node (lf 5973155865) (lf 131953475846196) (lf 5973155865) (lf 5973155865)) (node (lf 17248559295) (lf 9076473705580984451092) (lf 17248559295) (lf 17248559295)) (lf 7315693637) (lf 3375445)) (node (node (lf 1368229) (lf 140754333794312) (lf 1368229) (lf 1368229)) (node (lf 128107668906121) (lf 882796791798988838) (lf 128107668906121) (lf 128107668906121)) (lf 62129856929839) (lf 878307490654584856))))) (node (node (node (node (node (lf 90117) (lf 1144021517937393688) (lf 90117) (lf 90117)) (node (lf 1908903) (lf 1130537656284774412) (lf 1908903) (lf 1908903)) (node (lf 1679563) (lf 1107976775717748774) (lf 1679563) (lf 1679563)) (lf 16175194347)) (node (node (lf 79791760533807327459983364) (lf 94567664025616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174817425) (lf 1130537660177088582) (lf 16174817425) (lf 16174817425)) (node (lf 102762974708232082422267924) (lf 1153056760107286632) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986913385)) (node (node (lf 9731956877) (lf 900819985864507422) (lf 9731956877) (lf 9731956877)) (node (lf 4362543129) (lf 9002902895471056437256) (lf 4362543129) (lf 4362543129)) (lf 2056403) (lf 3490079)) (node (node (lf 119307280507017) (lf 7896071254737473241142) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 891794095449096212) (lf 581699) (lf 581699)) (lf 15906709733) (lf 3408215))) (node (node (node (lf 1597579) (lf 12080930868) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1130504671606538262) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 9003074058645175894072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1657386792662171752)) (node (node (lf 7379382255801213173892) (lf 7527172381168909221904) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64325255864341) (lf 1130538761970434152) (lf 64325255864341) (lf 64325255864341)) (lf 119311441649815) (lf 2056435)) (node (node (lf 46732801155093) (lf 95669054717996) (lf 46732801155093) (lf 46732801155093)) (node (lf 516139) (lf 9002686724887965515788) (lf 516139) (lf 516139)) (lf 15101321431) (lf 3457325)) (node (node (lf 14765490316) (lf 117660629778496) (lf 14765490316) (lf 14765490316)) (node (lf 1026932878448541828) (lf 8707691947592964833302) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449927719) (lf 3309923))) (node (node (node (lf 13221568645) (lf 112163272949836) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 1130504672680280102) (lf 34637770711055) (lf 34637770711055)) (node (lf 122059348295822) (lf 8560262135479863541828) (lf 122059348295822) (lf 122059348295822)) (lf 16577880275)) (node (node (lf 13758472331) (lf 1008889885857398808) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 8559928836122088685576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5973401673) (lf 141304358772929)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575917) (lf 8707610878401625505806) (lf 4362575917) (lf 4362575917)) (lf 140752589652184) (lf 3375425)) (node (node (lf 1297089471254298640) (lf 123158993305676) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 48933703852103) (lf 140747555340310) (lf 48933703852103) (lf 48933703852103)) (lf 7047274569) (lf 3252619))) (node (node (node (lf 4765048839) (lf 1144046255204073539) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 1130537659237564472) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716465226405969936) (lf 1044953867785797712) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8523800663)) (node (node (lf 9731956871) (lf 918817892505059352) (lf 9731956871) (lf 9731956871)) (node (lf 135802505322663) (lf 747672310303211528) (lf 135802505322663) (lf 135802505322663)) (lf 123159866572952) (lf 3211529)) (node (node (lf 1677910025) (lf 864790090139303988) (lf 1677910025) (lf 1677910025)) (node (lf 8523341855) (lf 9002983963562884136974) (lf 8523341855) (lf 8523341855)) (lf 1925315) (lf 3342663)) (node (node (lf 15369412773) (lf 1130504670667014152) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527527676485877828) (lf 972867685371740196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129722712141) (lf 107212047630352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884254) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 1130531059349127182) (lf 1351817) (lf 1351817)) (node (lf 1663115) (lf 1153029269094957112) (lf 1663115) (lf 1663115)) (lf 16175194287)) (node (node (lf 9740205143287027277828) (lf 7084360451406527102992) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282405043) (lf 138004279394384) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1153056760375722092) (lf 48934106488855) (lf 48934106488855)) (lf 7986815033)) (node (node (lf 1204243) (lf 1008911876090232862) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 1098953083654373384) (lf 101717107974297) (lf 101717107974297)) (lf 6510321749) (lf 3260709)) (node (node (lf 119309428007049) (lf 7896107283534492270646) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 9003074038853966594068) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3391835))) (node (node (node (lf 872488965) (lf 918841539252813888) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059404) (lf 1062931983686795286) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1153055657374416952) (lf 130305886822541) (lf 130305886822541)) (lf 141303419363565)) (node (node (lf 11476770955) (lf 112159850332176) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 1108015258960576620) (lf 99517816152213) (lf 99517816152213)) (lf 135804653068487) (lf 14093884496544902398014)) (node (node (lf 12147925139) (lf 100067101294636) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 8560262104693537964044) (lf 1564861) (lf 1564861)) (lf 17114587351) (lf 3391797)) (node (node (lf 86441664369572064459407374) (lf 139650862661696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 882787995705966614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040927463) (lf 3309929))) (node (node (node (lf 11074183301) (lf 1144026463994478659) (lf 11074183301) (lf 11074183301)) (node (lf 11142328842320922066958) (lf 1130531060959739942) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071978770662473870) (lf 9076861041537218084932) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007157)) (node (node (lf 13758505101) (lf 95667712540696) (lf 13758505101) (lf 13758505101)) (node (lf 65424767508519) (lf 6789068426640514777096) (lf 65424767508519) (lf 65424767508519)) (lf 6510288981) (lf 1157564758318907584)) (node (node (lf 118209782161559) (lf 109962840309806) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 8707691943194918322190) (lf 12685058221) (lf 12685058221)) (lf 843843) (lf 3506497)) (node (node (lf 352291) (lf 15033172052) (lf 352291) (lf 352291)) (node (lf 48933166964745) (lf 9076843001849941131286) (lf 48933166964745) (lf 48933166964745)) (lf 16175145189) (lf 3449251))) (node (node (node (lf 13355786375) (lf 6641512492847125954576) (lf 13355786375) (lf 13355786375)) (node (lf 16174669997) (lf 138001863278660) (lf 16174669997) (lf 16174669997)) (node (lf 16309215443) (lf 1099005860212703312) (lf 16309215443) (lf 16309215443)) (lf 69826975031351)) (node (node (lf 783705509597364358) (lf 10201235480) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 8560117987306438590472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761883) (lf 3326217)) (node (node (lf 1677893641) (lf 9371810779537410097204) (lf 1677893641) (lf 1677893641)) (node (lf 12819292335) (lf 9003074035555431710734) (lf 12819292335) (lf 12819292335)) (lf 8929278100447367282850) (lf 3391821)) (node (node (lf 10847144907794593103878) (lf 1130522262853320712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 1098968476817162276) (lf 110514274869385) (lf 110514274869385)) (lf 1080994218402152652) (lf 963877532305375248)))) (node (node (node (node (lf 1335429) (lf 1335326) (lf 1335429) (lf 1335429)) (node (lf 1908873) (lf 1130494775867523092) (lf 1908873) (lf 1908873)) (node (lf 59928820162629) (lf 1044936275599687736) (lf 59928820162629) (lf 59928820162629)) (lf 16040911023)) (node (node (lf 13490004103) (lf 7379517363785671557136) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 1130531064315183192) (lf 16308953267) (lf 16308953267)) (lf 103366625961301253300994070) (lf 7852466233)) (node (node (lf 12013707411) (lf 117653516222494) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8781695088973470040072) (lf 12953526453) (lf 12953526453)) (lf 1843421) (lf 3211559)) (node (node (lf 972878684850667656) (lf 8855401025763917086774) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 46734412161093) (lf 9076536757075279380502) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3375457))) (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (node (lf 12684992677) (lf 140754333909014) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097464460) (lf 8560181070686570725444) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419347177)) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1130537662861443182) (lf 134702591025301) (lf 134702591025301)) (lf 8191327264458147414166) (lf 141304358887647)) (node (node (lf 810731505810817156) (lf 11543412780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564851) (lf 9076861010750892507148) (lf 1564851) (lf 1564851)) (lf 12986944728738600517712) (lf 3424567)) (node (node (lf 4362330129) (lf 13422461000) (lf 4362330129) (lf 4362330129)) (node (lf 15503909063) (lf 1153029266813255702) (lf 15503909063) (lf 15503909063)) (lf 16577847527) (lf 3285391))) (node (node (node (lf 1006706695) (lf 688195) (lf 1006706695) (lf 1006706695)) (node (lf 11745452175) (lf 1130511270958104632) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192781) (lf 1071965570347958342) (lf 62128917192781) (lf 62128917192781)) (lf 134706416615604)) (node (node (lf 7527046280383705464964) (lf 8264952076524132401176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855638) (lf 7305586267904576503816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973286937) (lf 3195139)) (node (node (lf 963870386017198226) (lf 123156980039726) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362592303) (lf 8707745986390446866446) (lf 4362592303) (lf 4362592303)) (lf 1990885) (lf 3195205)) (node (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1153051257046138902) (lf 44535120437257) (lf 44535120437257)) (lf 1925227) (lf 3416479))) (node (node (node (lf 11208417415) (lf 7526956208386795044880) (lf 11208417415) (lf 11208417415)) (node (lf 16174669969) (lf 1130537660042870852) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369477) (lf 140753863868496) (lf 48933972369477) (lf 48933972369477)) (lf 140204310323383)) (node (node (lf 44531361898505) (lf 139648178307096) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 7305793433487435923464) (lf 1515577) (lf 1515577)) (lf 104576584825608356753915930) (lf 3457297)) (node (node (lf 48929945329673) (lf 12080283700) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1153055654555844622) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 3178833)) (node (node (lf 15503515783) (lf 1130534357481406472) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906181) (lf 1153051257985663012) (lf 128107668906181) (lf 128107668906181)) (lf 1080994217999302828) (lf 1143993478645571600)))) (node (node (node (node (lf 1335431) (lf 11544059948) (lf 1335431) (lf 1335431)) (node (lf 3154468875) (lf 1130531059751780372) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947140) (lf 8707836081472738623544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946281)) (node (node (lf 10268844169) (lf 7379562399781945344016) (lf 10268844169) (lf 10268844169)) (node (lf 29140480991253) (lf 140754334449752) (lf 29140480991253) (lf 29140480991253)) (lf 119311441748119) (lf 1693418338057388088)) (node (node (lf 14161436819) (lf 1080987063388209182) (lf 14161436819) (lf 14161436819)) (node (lf 864792845495992472) (lf 9076861008551869251592) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510338079) (lf 3326247)) (node (node (lf 14832279693) (lf 139650191573046) (lf 14832279693) (lf 14832279693)) (node (lf 1026932878649893058) (lf 9076545764274534137878) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7047274567) (lf 3490145))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 1130531060825522212) (lf 15906218125) (lf 15906218125)) (node (lf 16040681615) (lf 1062957271447371844) (lf 16040681615) (lf 16040681615)) (lf 1990771)) (node (node (lf 9887797105876965343236) (lf 819738698689265688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936804533563976614036) (lf 140754334679156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332287348821) (lf 9445881521099197104318)) (node (node (lf 47830836371475) (lf 139649520484396) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 9076473702282449567758) (lf 2056371) (lf 2056371)) (lf 123709958095064) (lf 3391803)) (node (node (lf 6509764625) (lf 131954818023496) (lf 6509764625) (lf 6509764625)) (node (lf 44535120453701) (lf 1044917583902015510) (lf 44535120453701) (lf 44535120453701)) (lf 16577781927) (lf 3457393))) (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (node (lf 12819226767) (lf 1130531062167699512) (lf 12819226767) (lf 12819226767)) (node (lf 53331750363153) (lf 8560262136579375169606) (lf 53331750363153) (lf 53331750363153)) (lf 2023543)) (node (node (lf 9961376916589078724614) (lf 100065759117336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135802102669479) (lf 9076473698983914684424) (lf 135802102669479) (lf 135802102669479)) (lf 123709622395033) (lf 3449251)) (node (node (lf 1253401) (lf 8264961099116549947444) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 1098956382189256718) (lf 4228309023) (lf 4228309023)) (lf 1990887) (lf 3211591)) (node (node (lf 10773348927598900822020) (lf 139653010145376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 747687703466000420) (lf 57730333810761) (lf 57730333810761)) (lf 15906726091) (lf 3441023))) (node (node (node (lf 1122313) (lf 864770297587548176) (lf 1122313) (lf 1122313)) (node (lf 16174653585) (lf 1130522267014070342) (lf 16174653585) (lf 16174653585)) (node (lf 64327135043605) (lf 1153055659521900632) (lf 64327135043605) (lf 64327135043605)) (lf 1144050111280234678)) (node (node (lf 5435957261) (lf 819754091852234782) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 9002893888271801679880) (lf 4362543159) (lf 4362543159)) (lf 2056413) (lf 3162391)) (node (node (lf 48932092846089) (lf 139650057355316) (lf 48932092846089) (lf 48932092846089)) (node (lf 17248559293) (lf 738671708118220820) (lf 17248559293) (lf 17248559293)) (lf 7315693605) (lf 3391829)) (node (node (lf 12416508069) (lf 1130494775330652172) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 891803991053746214) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826572574767) (lf 900809545872900120))))) (node (node (node (node (node (lf 155653) (lf 95668450738206) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 1130538755796418572) (lf 12416508041) (lf 12416508041)) (node (lf 15772262603) (lf 9076861025044543668262) (lf 15772262603) (lf 15772262603)) (lf 16175194343)) (node (node (lf 9740205138888510980100) (lf 7084333429808762830864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1080969475363537040) (lf 1130538759688732742) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 102762974726248130400518164) (lf 9076870070726705397868) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986913369)) (node (node (lf 9731956873) (lf 918834384642424862) (lf 9731956873) (lf 9731956873)) (node (lf 11511056563710617616408) (lf 972852292208951304) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 2056395) (lf 3244321)) (node (node (lf 119309428007063) (lf 8265006136212335362102) (lf 119309428007063) (lf 119309428007063)) (node (lf 614467) (lf 8560181044298291658772) (lf 614467) (lf 614467)) (lf 16443580645) (lf 3424599))) (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (node (lf 11068316684945203691532) (lf 1130512368188047382) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114897932) (lf 9076861034940148318264) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1657386792662171728)) (node (node (lf 1138699) (lf 8855337954478412857360) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 140754334580840) (lf 33538661720085) (lf 33538661720085)) (lf 135804250415255) (lf 2056427)) (node (node (lf 10182836929063844724740) (lf 7084360466799689891884) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516123) (lf 9076473701182937939980) (lf 516123) (lf 516123)) (lf 1843423) (lf 3506477)) (node (node (lf 120958896734348) (lf 8855446067257749012544) (lf 120958896734348) (lf 120958896734348)) (node (lf 1630279) (lf 8781478923887937257494) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 3178857))) (node (node (node (lf 10000375941) (lf 963882476215304259) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1130511269750145062) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855441318030) (lf 8707908145663846449220) (lf 130855441318030) (lf 130855441318030)) (lf 16577880243)) (node (node (lf 9731940485) (lf 10200793112) (lf 9731940485) (lf 9731940485)) (node (lf 9002857885867424645268) (lf 8707502788712033533960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 48934106505241) (lf 141303419248833)) (node (node (lf 118207768879251) (lf 7527136368864564609070) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 9076545759876487626766) (lf 4094074925) (lf 4094074925)) (lf 843877) (lf 3408193)) (node (node (lf 1297089473536000016) (lf 131955086458956) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 57729796874311) (lf 9076770944255903072278) (lf 57729796874311) (lf 57729796874311)) (lf 7047258185) (lf 3375481))) (node (node (node (lf 9597689991) (lf 17046986878) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 1130538758749208632) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078722576) (lf 1062968266563715152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 8523800631)) (node (node (lf 11745239183) (lf 8855355973274968883224) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 8560036922513145774088) (lf 135801968320663) (lf 135801968320663)) (lf 778333) (lf 3227913)) (node (node (lf 3825410071) (lf 7896071253637961613364) (lf 3825410071) (lf 3825410071)) (node (lf 12953575607) (lf 8707908115977032499214) (lf 12953575607) (lf 12953575607)) (lf 1925283) (lf 3424585)) (node (node (lf 8412526040113556504708) (lf 1130511267736879112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 1044925280483409956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129722466349) (lf 878307490117713936)))) (node (node (node (node (lf 1106053) (lf 5637693470) (lf 1106053) (lf 1106053)) (node (lf 1908901) (lf 1130534357884059662) (lf 1908901) (lf 1908901)) (node (lf 1679437) (lf 891813886658396216) (lf 1679437) (lf 1679437)) (lf 17114718443)) (node (node (lf 84122371432583) (lf 8264952072126085890064) (lf 84122371432583) (lf 84122371432583)) (node (lf 12148170899) (lf 138005084799056) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1153056760912593012) (lf 65426915254295) (lf 65426915254295)) (lf 7986683961)) (node (node (lf 1543675923) (lf 12885426206) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1107960283043332104) (lf 12953526455) (lf 12953526455)) (lf 6510321741) (lf 3309861)) (node (node (lf 828746454143238280) (lf 109963377180726) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 9076861015148939018260) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3440987))) (node (node (node (lf 1409359877) (lf 105558753960000) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856010252) (lf 1098960780705824790) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464516) (lf 1153056756886061112) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 141303419363561)) (node (node (lf 13624254603) (lf 9664364560) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 1130538762238869612) (lf 134702322573477) (lf 134702322573477)) (lf 135804653068439) (lf 14093884496544365527102)) (node (node (lf 10268876933) (lf 105564659515436) (lf 10268876933) (lf 10268876933)) (node (lf 1548467) (lf 9002983962463372509196) (lf 1548467) (lf 1548467)) (lf 2089183) (lf 3424565)) (node (node (lf 2080579601) (lf 8855355999663247949896) (lf 2080579601) (lf 2080579601)) (node (lf 12027736550504384708614) (lf 8560172038198548529174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577798375) (lf 3342697))) (node (node (node (lf 13221666949) (lf 1144026468625399884) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 1130537658029604902) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395977) (lf 972886377069412422) (lf 53331750395977) (lf 53331750395977)) (lf 7852564565)) (node (node (lf 11610988677) (lf 6715425574329711493144) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 7969660047360073564168) (lf 65424767508503) (lf 65424767508503)) (lf 5973385289) (lf 1157564758318907584)) (node (node (lf 118209782145159) (lf 112161863598126) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548469) (lf 9002839848374808018958) (lf 1548469) (lf 1548469)) (lf 106994141370981130044981282) (lf 3522881)) (node (node (lf 1351843) (lf 16107044948) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 1153049058022850582) (lf 57729259986953) (lf 57729259986953)) (lf 15638241481) (lf 3539321))) (node (node (node (lf 10134610055) (lf 6715299469142098378768) (lf 10134610055) (lf 10134610055)) (node (lf 1581231) (lf 1130522266879852612) (lf 1581231) (lf 1581231)) (node (lf 14430134419) (lf 1099008059235991632) (lf 14430134419) (lf 14430134419)) (lf 140204310421719)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 8707691939896383438856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778323) (lf 3195149)) (node (node (lf 3825410069) (lf 8265042163909842763828) (lf 3825410069) (lf 3825410069)) (node (lf 17114325175) (lf 9076861011850404134926) (lf 17114325175) (lf 17114325175)) (lf 1876069) (lf 3440973)) (node (node (lf 10847144912192639614982) (lf 1130531058946473992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906183) (lf 1107975676206120996) (lf 128107668906183) (lf 128107668906183)) (lf 1080994218402152620) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 548894) (lf 1597573) (lf 1597573)) (node (lf 15637880969) (lf 1130504671472320532) (lf 15637880969) (lf 15637880969)) (node (lf 44535388872717) (lf 1062950674377605176) (lf 44535388872717) (lf 44535388872717)) (lf 17114718383)) (node (node (lf 110510650499205) (lf 8264961079325340647440) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 1130533263338471512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 103367511432038939215151126) (lf 7047159865)) (node (node (lf 14161191059) (lf 688158) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703129) (lf 9003056017858387312648) (lf 106115288703129) (lf 106115288703129)) (lf 1810637) (lf 3227943)) (node (node (lf 972878684850651272) (lf 123157516910646) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681079912863791333380) (lf 1153011674626949142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3408225))) (node (node (node (lf 4630618117) (lf 13087801408) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 1130504672546062372) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472097415308) (lf 9002902928456405270596) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16175177961)) (node (node (lf 42332338626571) (lf 123154966773776) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915996881045) (lf 1130538762373087342) (lf 103915996881045) (lf 103915996881045)) (lf 9076798002144061571222) (lf 141304358887615)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 6124994650483552600078) (lf 1564843) (lf 1564843)) (lf 141302345490649) (lf 3522871)) (node (node (lf 6509813777) (lf 1144024264971288648) (lf 6509813777) (lf 6509813777)) (node (lf 14430036103) (lf 891795194960723990) (lf 14430036103) (lf 14430036103)) (lf 16040911047) (lf 3342703))) (node (node (node (lf 1543577607) (lf 139646433132611) (lf 1543577607) (lf 1543577607)) (node (lf 12819226791) (lf 1130512370469748792) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395921) (lf 1098987168514834502) (lf 53331750395921) (lf 53331750395921)) (lf 16443654324)) (node (node (lf 1171471) (lf 98966247473176) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 675614716265152520) (lf 135802102669491) (lf 135802102669491)) (lf 123709622509769) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 131953073193006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592287) (lf 891790796914212878) (lf 4362592287) (lf 4362592287)) (lf 1876163) (lf 3293509)) (node (node (lf 1351717) (lf 9372026971011221946454) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 9076870023447705403414) (lf 57730333745221) (lf 57730333745221)) (lf 7449976939) (lf 3359103))) (node (node (node (lf 13355901063) (lf 684626313834856464) (lf 13355901063) (lf 13355901063)) (node (lf 1581229) (lf 1130538759554515012) (lf 1581229) (lf 1581229)) (node (lf 46734814781461) (lf 9003074076237361938520) (lf 46734814781461) (lf 46734814781461)) (lf 140204310192311)) (node (node (lf 5435957263) (lf 810742494416699422) (lf 5435957263) (lf 5435957263)) (node (lf 35737953558581) (lf 882780299124572168) (lf 35737953558581) (lf 35737953558581)) (lf 1827037) (lf 3424531)) (node (node (lf 3825410057) (lf 8855446060660679245876) (lf 3825410057) (lf 3825410057)) (node (lf 4362575929) (lf 8559964871516177481748) (lf 4362575929) (lf 4362575929)) (lf 7047258149) (lf 3244369)) (node (node (lf 100617059360903) (lf 1130537656016338952) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502109321) (lf 828753596270444582) (lf 119310502109321) (lf 119310502109321)) (lf 1957999) (lf 1144021517400522768)))) (node (node (node (node (lf 1597575) (lf 11543273516) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 1098959681194197012) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 9002983986652628320312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856946257)) (node (node (lf 110511187435657) (lf 864770298930003984) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538930286629) (lf 1130533264412213352) (lf 33538930286629) (lf 33538930286629)) (lf 122610110881991) (lf 1693417238545760312)) (node (node (lf 945853788350218387) (lf 15033171998) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499763) (lf 1153051256106614792) (lf 499763) (lf 499763)) (lf 8523604055) (lf 3375405)) (node (node (lf 12617678988) (lf 109964048269376) (lf 12617678988) (lf 12617678988)) (node (lf 918844288368394372) (lf 1153012774138593302) (lf 918844288368394372) (lf 918844288368394372)) (lf 7047274535) (lf 3514795))) (node (node (node (lf 9463472261) (lf 1144024267454660680) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 1130537657895387172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 1098986069003206724) (lf 14966907023) (lf 14966907023)) (lf 111830139851395719213236274)) (node (node (lf 9731940491) (lf 864774695634059288) (lf 9731940491) (lf 9731940491)) (node (lf 9002857885867424759972) (lf 140754334695542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5973401685) (lf 9408965512754617893054)) (node (node (lf 47832447049751) (lf 7084360467899201519662) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065187498) (lf 738668409583337486) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1153045214564942040) (lf 3440955)) (node (node (lf 6510092313) (lf 139651399532616) (lf 6510092313) (lf 6510092313)) (node (lf 48933166964805) (lf 1062931982679932950) (lf 48933166964805) (lf 48933166964805)) (lf 15503777959) (lf 3482023))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (node (lf 16040583343) (lf 1062950675384467512) (lf 16040583343) (lf 16040583343)) (node (lf 62127843385361) (lf 9003056051943247773766) (lf 62127843385361) (lf 62127843385361)) (lf 8523800691)) (node (node (lf 9961448974183116652550) (lf 8265006119719660945432) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 1153003977105915912) (lf 135802102669463) (lf 135802102669463)) (lf 123159866687688) (lf 3482023)) (node (node (lf 1677910037) (lf 8855256909476329340980) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 1107963581578215438) (lf 8523341879) (lf 8523341879)) (lf 1892547) (lf 3227975)) (node (node (lf 12148121765) (lf 139654083887216) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 828752496758816804) (lf 48933703852041) (lf 48933703852041)) (lf 16040943787) (lf 3473791))) (node (node (node (lf 40133315338245) (lf 79170474590224) (lf 40133315338245) (lf 40133315338245)) (node (lf 1581201) (lf 1130531063107223622) (lf 1581201) (lf 1581201)) (node (lf 102762974726248130400632900) (lf 9003074085033454960744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1112522164304265398)) (node (node (lf 5435957257) (lf 864790088797028382) (lf 5435957257) (lf 5435957257)) (node (lf 3825655833) (lf 891787498379329544) (lf 3825655833) (lf 3825655833)) (lf 1827019) (lf 3277079)) (node (node (lf 84122774184073) (lf 7379562420672666271798) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559289) (lf 828743700665794580) (lf 17248559289) (lf 17248559289)) (lf 7852564549) (lf 3424597)) (node (node (lf 11208532105) (lf 1130504670935449612) (lf 11208532105) (lf 11208532105)) (node (lf 1044945627757707400) (lf 1044926379995037734) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503584177088541573222) (lf 10200834072))))) (node (node (node (node (node (lf 286739) (lf 107214061027358) (lf 286739) (lf 286739)) (node (lf 15637880999) (lf 1130504671069667342) (lf 15637880999) (lf 15637880999)) (node (lf 13758980235) (lf 882806687403638840) (lf 13758980235) (lf 13758980235)) (lf 17114734831)) (node (node (lf 9740205143286557491204) (lf 95667175669776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 140754334302278) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9076897092324469669996) (lf 1761367) (lf 1761367)) (lf 7986913337)) (node (node (lf 9731940489) (lf 12214255646) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719541) (lf 1044909887320621064) (lf 106115288719541) (lf 106115288719541)) (lf 1126021967398977738) (lf 3178789)) (node (node (lf 119307280490633) (lf 8855301946572114755638) (lf 119307280490633) (lf 119307280490633)) (node (lf 680003) (lf 1044916484390387732) (lf 680003) (lf 680003)) (lf 15638241477) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 900819991971561526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 1130522263792844822) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713566560397) (lf 1153051259327840312) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792662138960)) (node (node (lf 1006739467) (lf 109960827043856) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1130537662727225452) (lf 64324987297813) (lf 64324987297813)) (lf 135804116164807) (lf 2089087)) (node (node (lf 10268876947) (lf 98967589650476) (lf 10268876947) (lf 10268876947)) (node (lf 417835) (lf 738667310071709708) (lf 417835) (lf 417835)) (lf 17114603743) (lf 3359023)) (node (node (lf 2080563215) (lf 123158187999296) (lf 2080563215) (lf 2080563215)) (node (lf 12027664485213765386246) (lf 9002839852772854530070) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7986798631) (lf 3211625))) (node (node (node (lf 11074117765) (lf 13691543628) (lf 11074117765) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 1130512369261789222) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130856783528078) (lf 8781713136357328388164) (lf 130856783528078) (lf 130856783528078)) (lf 16309182643)) (node (node (lf 112709673787525) (lf 94568200896536) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 9076437670186895654920) (lf 1499191) (lf 1499191)) (lf 5973401625) (lf 141304291786976)) (node (node (lf 100615582834823) (lf 105564793733166) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559221) (lf 7969822180245194080270) (lf 12953559221) (lf 12953559221)) (lf 827459) (lf 3440961)) (node (node (lf 303139) (lf 139651667968076) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 8707908120375079010326) (lf 44535120453641) (lf 44535120453641)) (lf 7584161865) (lf 3408249))) (node (node (node (lf 10134560903) (lf 17046683715) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 140754334187576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1098997064119550032) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 11745222795) (lf 112160387203096) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 828737103596027912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761939) (lf 3260681)) (node (node (lf 31337759301641) (lf 8265006135112823734324) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 8781695092272004923406) (lf 12953575599) (lf 12953575599)) (lf 1990851) (lf 3539273)) (node (node (lf 1368103) (lf 1130512367248523272) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1062939679261327396) (lf 119310502125765) (lf 119310502125765)) (lf 132507057873101) (lf 79170474893328)))) (node (node (node (node (lf 1138821) (lf 117653516083230) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 1130537656418992142) (lf 1515657) (lf 1515657)) (node (lf 44535388921925) (lf 1153030368606601272) (lf 44535388921925) (lf 44535388921925)) (lf 16040943791)) (node (node (lf 10268778631) (lf 98965710602256) (lf 10268778631) (lf 10268778631)) (node (lf 16308936883) (lf 138005219033168) (lf 16308936883) (lf 16308936883)) (lf 65426780905495) (lf 7852597337)) (node (node (lf 82814444134824463330082835) (lf 13422362654) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719513) (lf 140746615816200) (lf 106115288719513) (lf 106115288719513)) (lf 6241820749) (lf 3326245)) (node (node (lf 972861642219094152) (lf 112162400469046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1728707) (lf 738672807629848598) (lf 1728707) (lf 1728707)) (lf 15906676901) (lf 3473755))) (node (node (node (lf 2483101701) (lf 1008913531800387648) (lf 2483101701) (lf 2483101701)) (node (lf 11611234469) (lf 1130537656955863062) (lf 11611234469) (lf 11611234469)) (node (lf 990904631520952460) (lf 891820483728162884) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175194345)) (node (node (lf 11476787339) (lf 1143993478645710864) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 140753326931995) (lf 101716973625493) (lf 101716973625493)) (lf 135804116066455) (lf 115457101795695841518534718)) (node (node (lf 12147957909) (lf 109962706092076) (lf 12147957909) (lf 12147957909)) (node (lf 1548459) (lf 9003056020057410568204) (lf 1548459) (lf 1548459)) (lf 1843297) (lf 3359031)) (node (node (lf 4362330137) (lf 112163608428616) (lf 4362330137) (lf 4362330137)) (node (lf 14430052551) (lf 9002893895968383074326) (lf 14430052551) (lf 14430052551)) (lf 15638257863) (lf 3359083))) (node (node (node (lf 13221798021) (lf 117653516222531) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 1130538757541249062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418185) (lf 1044943972181082182) (lf 62127843418185) (lf 62127843418185)) (lf 7852433461)) (node (node (lf 13758472325) (lf 7084360455804573614104) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 6124994647185017716744) (lf 30239992635415) (lf 30239992635415)) (lf 5973385241) (lf 141303352131776)) (node (node (lf 819738705199775878) (lf 11677630510) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548461) (lf 9076626824669780443150) (lf 1548461) (lf 1548461)) (lf 1892581) (lf 3547567)) (node (node (lf 1368227) (lf 17046683732) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 9003074039953478221846) (lf 48933703852101) (lf 48933703852101)) (lf 16175145161) (lf 3187075))) (node (node (node (lf 11208351879) (lf 7084234350616960499728) (lf 11208351879) (lf 11208351879)) (node (lf 1433745) (lf 1130531062973005892) (lf 1433745) (lf 1433745)) (node (lf 16309182611) (lf 1108015258624950352) (lf 16309182611) (lf 16309182611)) (lf 140204310421687)) (node (node (lf 9346855575561) (lf 123155503644696) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 9002839845076273135624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778315) (lf 3244303)) (node (node (lf 5972893717) (lf 109963242962996) (lf 5972893717) (lf 5972893717)) (node (lf 17114325167) (lf 1153051256509267982) (lf 17114325167) (lf 17114325167)) (lf 7315726437) (lf 3457357)) (node (node (lf 12282355879) (lf 1062924287105400840) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125705) (lf 140748494864420) (lf 119310502125705) (lf 119310502125705)) (lf 8855504637150434525356) (lf 9664225296)))) (node (node (node (node (lf 1138823) (lf 1597470) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 1130512368053829652) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928820162573) (lf 1098979471933440056) (lf 59928820162573) (lf 59928820162573)) (lf 9372026984762366017710)) (node (node (lf 10268778629) (lf 100065222246416) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 1130537661385048152) (lf 1482805) (lf 1482805)) (lf 119311441748167) (lf 1693418338862825560)) (node (node (lf 12013723795) (lf 14362001438) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 1153049057083326472) (lf 12416622745) (lf 12416622745)) (lf 6510338135) (lf 3260711)) (node (node (lf 253979) (lf 131953610063926) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 7305658333195195957270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3440993))) (node (node (node (lf 2483200005) (lf 109956800512067) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 137999715794980) (lf 15906218149) (lf 15906218149)) (node (lf 16040681671) (lf 972885277557784644) (lf 16040681671) (lf 16040681671)) (lf 17248952557)) (node (node (lf 42334217707533) (lf 131951059927056) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 140754334629998) (lf 134702859460773) (lf 134702859460773)) (lf 9076798001593970114710) (lf 140204310388927)) (node (node (lf 47830836387863) (lf 123156845821996) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 6789077437138304417806) (lf 2056383) (lf 2056383)) (lf 141302345474265) (lf 3277113)) (node (node (lf 6510092319) (lf 117661166649416) (lf 6510092319) (lf 6510092319)) (node (lf 8486466154191170060422) (lf 9076689879462610255894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911015) (lf 3375473))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 138001057972280) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418129) (lf 1107994367903793222) (lf 62127843418129) (lf 62127843418129)) (lf 134706416615604)) (node (node (lf 25840603766799) (lf 7084369463003828371480) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505339063) (lf 7969669054559328321544) (lf 135802505339063) (lf 135802505339063)) (lf 123709622509721) (lf 3293443)) (node (node (lf 963870386017198214) (lf 139649654702126) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523358271) (lf 1044913185855504398) (lf 8523358271) (lf 8523358271)) (lf 1876131) (lf 3342661)) (node (node (lf 10773132750418740527108) (lf 139652339056726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 9076897045045469675542) (lf 48933166948361) (lf 48933166948361)) (lf 109412288176133265261412394) (lf 3383707))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (node (lf 1417361) (lf 140754334285892) (lf 1417361) (lf 1417361)) (node (lf 64327403610181) (lf 9076861052532334362712) (lf 64327403610181) (lf 64327403610181)) (lf 1144050111280365782)) (node (node (lf 1140957193) (lf 11543085086) (lf 1140957193) (lf 1140957193)) (node (lf 31339772813337) (lf 7969876220142187741192) (lf 31339772813337) (lf 31339772813337)) (lf 1810643) (lf 3195157)) (node (node (lf 5972893705) (lf 123157382692916) (lf 5972893705) (lf 5972893705)) (node (lf 1441187619047702584) (lf 9002686729286012026900) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852630117) (lf 3342673)) (node (node (lf 8486322024707295297670) (lf 1130538755527983112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1153022670817132582) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574827) (lf 107212584501272)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1130538756333289492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 9076770962947600744504) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129856913489)) (node (node (lf 13490069641) (lf 8265006115321614434320) (lf 13490069641) (lf 13490069641)) (node (lf 31339638464533) (lf 1130534363923857512) (lf 31339638464533) (lf 31339638464533)) (lf 122610110881943) (lf 1040507)) (node (node (lf 1220629) (lf 16107044894) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 1153055654153191432) (lf 499755) (lf 499755)) (lf 6376054815) (lf 3391789)) (node (node (lf 14765162636) (lf 112163071557696) (lf 14765162636) (lf 14765162636)) (node (lf 8412634141899923931268) (lf 828744800177422358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986864231) (lf 3162467))) (node (node (node (lf 10000343173) (lf 1144024264971190339) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1130538757407031332) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 1107993268392165444) (lf 16040648847) (lf 16040648847)) (lf 16577896691)) (node (node (lf 112709673787531) (lf 918817891967811608) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 8707493781512778776584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 48934106603545) (lf 141304358904033)) (node (node (lf 84022336846697872777953286) (lf 98967723868206) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 1153011674090078222) (lf 1548349) (lf 1548349)) (lf 140752589668572) (lf 3522875)) (node (node (lf 6510092305) (lf 13690896460) (lf 6510092305) (lf 6510092305)) (node (lf 57729259987013) (lf 1098960780235767830) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902) (lf 3506545))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (node (lf 16040452239) (lf 1130533261190987832) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192721) (lf 1153049061244076102) (lf 62128917192721) (lf 62128917192721)) (lf 7986896951)) (node (node (lf 9731956875) (lf 105563317338136) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 738665111048454152) (lf 135801968418983) (lf 135801968418983)) (lf 1008925627905540248) (lf 3547567)) (node (node (lf 13745439023113) (lf 100067638165556) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 140747018469390) (lf 4228243487) (lf 4228243487)) (lf 1892515) (lf 3260743)) (node (node (lf 15369347237) (lf 1130485978969063432) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 882795692287361060) (lf 57729796874249) (lf 57729796874249)) (lf 15772246187) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 9663922192) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974465) (lf 1130533262130511942) (lf 1974465) (lf 1974465)) (node (lf 102762089264516544363790356) (lf 9076861061328427384936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050110474928310)) (node (node (lf 10035389073414974177288) (lf 1008905279020367902) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 7969885227341442498568) (lf 4362543157) (lf 4362543157)) (lf 2056415) (lf 3359007)) (node (node (lf 101715094462613) (lf 7527136373262611120182) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 7969822183543728963604) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852564517) (lf 3473749)) (node (node (lf 1515687) (lf 1130512367516958732) (lf 1515687) (lf 1515687)) (node (lf 8560262138234951729288) (lf 1062940778772955174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13503521126143666995246) (lf 10939990040))))))
set_option maxRecDepth 524288 in
private def p22477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa45f78d8d1b3d35de0e4838309160eac3b087910e321eac0f585c9048a18646bb4da7801a00746534d7797d2367c5f74d5d97ce01445ef8d5d15be00c41ec80f1167a01bc038806d17b6355c5f08b8f1b42058c6bb42398b3a05a40438bef0dd61ba43a087910f5a1c642e486190c36367c5f44231847208c419e4d658db22faa6aec05100d6019c03480651aae2e3c5ed8b3d1aba00140d38d651b4b083c5ee4d8d9b1a1c6a6b2c1c902ca0b2409f8d6503d935765ef806b17c201a45ed8067171e355c5f380511ab9368e3c887189abb0efc6ae8da183920efc1c085c90c32186c5f48bef1b3e1c4c38d87d10e821e843a98763072a0eac6bc85e3090e2fb42a685b30d6218ec33b4d9f839207b46bf81eb058e2fb411f85b30d6223746cec5610c2d366e11d80d3081a10ac5ef80310729366600680170ade2f9c2b9823b17be10ac0694d4780e62f6c03a8be10b52019c56f83cb00da2cf4028817701e2351a24fc49f0936141a6cbcd130f4936560188bdf07e62f8c1dc825b1b2705dc044425b81da00b45bd811100622f7c1c48d7b005228dc0788b3d0152009c0e981d103320cf412d8d529b2307242ce854c9b1f17b42b0865088ef0e042be8477072d36363a0876307511d7e1c1875f074d362e31f85910ad5362623c83969b0f164468e4d858712329a6c1c055028200140434d8182c6021a6bfc2d11ad135f634a868f17ba0acc5f54d7b805e00ac5934d798b4a123c1d54d778f56021c6bac7910dd10bbe2dc806b076d0bb6176833305dd35ce01e81011a9d342e0e38d0a9ad307246b44d718e2a1bbe3e186ee9adf128c1db4d6d801a05426b5c1c903d634d40434d698b3a017c0f64d67839204340b082c903da05046b2c717058b1ecc37e42c1858a0cb41604d638a520ebc2584d618a4614ea671c5250a7d19661b78ce282af0d041a1892682a7055c00c81528cab100c22145f38cb2154c32a45f18be615442f847238f7a1c8a6afc64f134135763d287cf0eb231e26adc59503c93566289853a96c30e242ca81e50256009c06183a2968f304407a8b61168d327e088815096d3153c2a88616968f2d1c5a4868f16992d865b086950d222d8a5b0cb610d262da2597c24d0d3e327a596c7410f591c260e483a90eb61d843e887910e121c640ed82f903d92cae07d8b2f165a1a445954b2f8d2a1a4c59746d18da21e92608cc1118d6318c3498c129aaf166c2ce8bfa9823355c63386911821355e34a868f182d355608881329aa702a40754d518a52141a6a7c0a901a519fe31f86568cf719ec2ad867e83ef16ec0fb4d4d8a2234322a1c4f509f211022a0c54309ea15026a5c5131a191cfe3f083290e9e1cfa399c7cb0e6523762d986b10cf1230e1c48591074522f66a588c3037e06d445e48c39a96230c0d988dc9a9706b40dd81b91215352633c867705ca12ca366c6b10d99351e1d48d250111349e02c8d269a8b0b2c0f64d438dc21b463688d418eb20ea269fc01b0ad531e62d483a987060ea2614c25d0d6a185a60fcc290d221a3c60f4c2998521a5463c4d3d8706018c1d54d3b85160cf269cc1c902c60b440408d3783da34d665186e09a670f1c6914d318dc21b443ac83a89a5f223c32788ac9a5b0214695c7091a531f443714d239a32348c04247739a261dca693c38307520214692c7591a471f3c37047d58faa1f5c3bc4d2187be0f144f3477d8f961df268fc61501d6110a68ec38907ea010c1d04d1b8ad61a8c32185069a330e0c0e487110eb207b433483aa9a2f01341d047c986a60dda36dc6db0f9134561c083949a271f3c3ac41d9838e0762315c58b0c5617ac64a85ec8c831a8c3204d11870215cc1e883949a1f162c3284d0d8a4a14ea320c6410a0d342e14f8575006e076a274c21d015e03aa212c6a10a5619d435c441f883e13a42124d098a161324299470199ae1c0236ac04d07391b4e00586d50da5341e64c87929a0b0dbc35e4d038b0e0e6a680c57503b133fe25083b699fb0b9436c4261815e09840754cfb8b7218fc16e867c99f30a4c19e4cf785160ba267ac04d02650a8e1518bea99e704440aa46bd8d421af239bc7b30e6d33c61c481cd009e009a3aac7910ea91c3e3e887088db318fc33e42558db21c3a128c25504a20cf2677c51119db100c2174ceb8d4207dc2db85bb0d7933a608b814e99cf04440a74c938a26324a672c5610ca5338e350852d0c2a1aea670c1cf0b7a07da37cc7b30df1337e31f865099bb14442174cdb8fa21d4a66cc7930f031f5c3c0471f8fa61c7a3c3c79d0f0d335e36d878499ab1454669c3490345325628a8c9499a31d4c3e887a6999f17642f64ccd8f761892665c5ad0ba133262a78678998f16cc33c47bb8faa1f5c3db46dd8dba1eea662c33904cd330e06781a2998307440e9833c997f03541334cbd868624ba65dc7450e571f4c3954cb9871a0e3c2834cb7897a11a42404cb588d21252659c4710a0d32c61a68caf825e0682656c1a3033e0d340994cab85120b4a654c3110325329e2c883a0994b1c1c651c7cf0e211d363f083770dbf1b7c3a6479f8da21e7c2a64c9f993e1ab2650c24d193f1f74394c7bd0e511c9e3eb8726993b044401346ff8fae1bfa64dc7df0e071e743814c998fae1f5264bc7d50fae1d0a64ac0d119270d3c0d14c9181420652647c4090881) (q (ReplayFast.packedGroup 6 0x35e45f1857917be00c404386e30dd21f443c887530e3211dc5f58bef0b0a18fc6e045798b5e15e26bcc5af07da12842e885531b5e19da6a3c0f11a6d33fe68e8bde81072f9404180048d9b18fc33b41c197d236bc33d40838422084c5ee8be100a22b7c0418be304062f6c0e08b8f1a8e2f8a0e0c48b1b25020e5ee8051010601cc5ed8dab02ea33fa041cdab17ba01445c781c101062f6a0e0c1671b85020e5ee8b8f02ce36ac1c1805100de2cf407881a701061bac37287410f861d8c3828d79040e2fb45f481c103860dcc2978bef0c5e1b326c9c3831b25370e0438d351b7d364e2d48d931b7f0b246db4db9830e36ce01f80a29aaf018c6ab8db69b5b059446c4da980c6022c6abcd570e3500160028da395be084c5f24d9587120e826c9c5a507551bee1a4819c80131d4c3e880630011001e3e786fa800b2f9400280069abb0b240f6457d871201242be4d23894a0b740a94cff9aba021a16bc403088d022e0e4808a85ab0b5416b82308957121c33d4005800a015c6d943f381ee2c9a002c00517c233fc2558bed04062f6c2d381c91a462e3c3af8be302ee0fcc0434d238b4e072416881ed0e221f3c3708d808ebf16bc1c5875e99ff0e2c6e1475f87da35ba2d8c38305a235e46db85a59b461d822bec42b073d12ae1018bdb000a2f84255857d1b8d12ae1c585ad146e00a40188d7b17be161c1f483b7073e129c2558429084e141a2bec54717c6015c0bd8dbf010d15e62c38dd28a93021c0168b7a800b080c5ed805704222f746ae854917c605ec04380050af2096c5c7457982f6015c164848b02821bf43d9875e8a93080c5ed80571aba08445ee8dab02ea021a2a3c38b0b5a0fb467f42078b420ea2003cbe5000e15242a285470afa2fb41038bdb00ae37141f9c6e90f221c642d242078afa2fb42b683f30a8e15e41038be28afb0fcc6e4856d0a8e16bc2e883e917be15f46e742e385be0b8c19e45798b5e0fb46e545478a8a2f842a385ad1b72364a2a3cbe10af2151c6c9457997c20fcc2a38be30af22f7c1c480590ada16c4044808502d200a46bd8b8f085636541cf45b18a8a350a2bcc059006215f40428da917d5151e2a28db887e715b42a4854517ce15dc2bc8beb17be0e241f985af07d20edc2a38be319be2fb42d88057040e2f6a2d8cdc50dd21e4438c820717b616960f682cb1b8d081e103868d17b9151e24383e9071235dc25184a10742340c5bd8b8f17da012420180551b5a057c08684330dc214443e785f309c61bec18b8141059a2f721f9c54517c201641f985b10b5a2f6c5f68d931b56348a1f9c05917ce15e45ef857717d615b42a3854507e62f8c6dd86eb0e821d8c2d28bed1b5318fc6d44dbb82ee02226d4c5470a8a1bac37487410f221d8c38c83ab1b52121c2458dbb17b50fce02c83891b560fcc6bb80850742340c37580490e821d8c1d5848709ba14440cf4dd196f6195e15986569b9b18e45f74d4585660e9e0b58b7a80131d6c63c400797ca001c1d380091b8d19fe0e480570117169c6a240099b9a2f8c004868d17d902260448001011500266e68be30b5e160c0048bdb00ae371437187d10ea637445ee867f17be0fa431a85d09ba70fa42e84009801237345f18dd18b061a4c6e7ccdf17d537362d783ed0b06372a679c17f19e5372e6e485d09aef0e246bb4dc98c662fba6ddc67d05ca2e3a003cbe517ce0e9c6dd8bdb000e371e1088bdc8cff0e0433f4dc5871602146e1c02900622f7c1f48587074119fe018839708ee11e433f8beb05662dea003c00717c6015c0bd80891b7f1b8c3e887530dd21e4438c80570d1a1a4c5f78bed17d618fc2c28dc1058e0b246df84af171d37060e485af03da168c5f4862d0d6217441d786769b7700246dd8be69b7f16bc1c583b70cfa0fa431f8bdf1b7a2faa694cd290ea536f601884768cff00c423b8beb0b0a19fa6ddc00717c61a343498bed17d636d631f85fd8b0a1942003c5af07160fb41db84a309422e3c5f680551b5a1b8c37586e90dc21f443a087910f9e1e843da87190df6001c5ed859f8392169c16881ec800f16bc1c583ed076e12845f684a3171e001c1668008800f16bc1c583ed076e12845f684a3171e121c0038009840e2f72003c05502ce1a1c0a08beb17de002400385850ba218643168be90baa167c2fe865d0a990e9e5f28be1074e36d45f24db99b56349a6bbc04d1aed36de0e485a903d936d602c8dab010a1bac3a08763040631e45ed4db384062f6a6d8cbe91b5f1ac45f74dad810a36ae014803117be0e242c38d7787e60e8269bc1c902ce0b2469b8088874f2f845f183a717ba35dc1038bda9aef2f8c6bb8be0874f01641c1817b0d1a1a4c0448bef17da2fac37586e90b5a18fc3a087910ec61c646d48bdb1b560b941d38b8e9b570e0c33e88dd090e2fa42d083aa9b530e0c0e485a903da0eac16384870cf935de02c81771aed364e5f08be300b22fb42d287590f9e1b846c94d9f8ec2368c0f54d77811235763758d578e821d8c63c43a789160e9a2d2c3830b4a12241d540699aba01a46ab8adf00d62f841e48da89aaf03c41e68b3d00e22f82034cd5d00a2367c56f806b00ce01a40328be1171e2f6c6ab8b3d1aee36a65f18d8717d61a446d24d9f97ce01440788b3d00de01c40368bdb1aae2f845c78d410f9e1e942e486190c36) (ReplayFast.packedGroup 6 0x16e45f48be1040e0e0c59e806d19e62dec6988172891700143448bed0d1e2fac16d8bdb00ae05a42458173010e2dec0188b2d17bd122e00282db17b6167437586e90e821e443b187191ad20b1c36c85b917c20e0c24542db8b760b6c36c454984b60e9e6c98be285670b446a0425b800a2b7c159848704b612845f684a3171e1a2c5ee81ff17b635fc16887110e2e1f3c3d986e10dfa058c6c142b395be152415980571a810e560e4824503d50ace1ca854915be00141d38bed0d062fac3da82b30be50e9e1ca825b0bf22e3c03a854915be16e416e83a71a1d0e5612d85f9171e01d42a4818515be001437186eb0dd234643e887410f222f6c3d087530f5a1c640e4859d03da0b1c679815516f600440168d5d17da0e2c002865f0d062fac1ca8bdf07ce329a1cac005070215cc1ca854d0b9210342e986190bc62f9c2c585ea9abb01d46798b7b000a16e427e86d907ce2fac5ef85711a8b11ec31dc381072d17e631d8bed15be15242fc80050d062fac0b180871a1e00b42ad854f1ba118ee56f85f904b616e40b18d0e8bf3096c1c580050dc61bac37487d10e821e443d087ad0e3234645ed81c90b3a35fc0f58d6917da0b1c2dc86d90cf619f45f5863b0ae217246d78be9048a17e459e8d9100e20e046b383b69a3307fc2a4c00517ba348c56f854900ae01540298bdb171e2cf412b81f68a93096c2dc854915be05d4687c25b07162b7c0028089010e03b4018802d1af62f7c5bd83e70daa0edc2158d9900d1152656f80050a92015c02a805317b62e3c59e825703ee348a2a4c25b000a1ba43c887190a92348c2dc80051aca373416382e517d22f6c2cc8751839207b22a4c25b0a922e3a37bc1c90b3a35722a4c6e90f221c6437587410f5a0e2c00286910d162fac5f685b90c7e35946e682c717d235a42cc8bdb00ee0edc1f38bdf0ae6172430d8d0f17cd096e56f8be100b236c4002859b07061bdc24383ab0eb21f3c37085490ec21e4438c875b0fa21d4c3a884a504b62fb43418beb17de0df40ff8bdb039207b41638d4506351d466cd8b8e8a93056c0c485488def2f846d88d9b171e061437b8bed15be0164002859b0b821a0c5f581ff17b634643e786e10ea2096c0b58b7b056604442708cf507f9366e37b8bed17c236c456f80590b6235060ff8bda8def2f846a086f71b610e9e67983a6840f072410382451b3d35065f08b8f15be058c6da8db115be0164002859b0706022404380ed005200c40168d7b17be2dec5968beb0ae22fbc1be80f1167a350405487cf0ea21e946cd85c917ce186430d86c90d622fa212dcadf00b20e0c12d8089010e00346e48d7a9b9b00143488beb17de18fc6e3c6b10ced36c600285c1042e2f7456f80591b8e01cc6d887410dd605d412d4dcb81de021212dc05904b507de03981cf05ca07da6e3c00517ba2b7c02c8b8f02ce36d4043803117be371c6914dc981da2b7c00280171b32366c0344d65800a1a446b24dc7800a1a445f58dc58c7e370e2c886509b83162c66f4db595be016437587411b631d8c0028dab8b360ea26c9cd93000905ce0168173010d368e073802684b7022412d80868917122c1d54d938d2a2f72659c511076e00642018525196535e63488bea9aef12443c2c4f30f0a1f2c3c64d6787ce2f7a691c68b17d92f963418bec965b18fc32bc5910cad1ed65bd802d0ebf05ac04347398dd62cb42e4439b800a28dc3418bef17d614dc2c8850708060e6a31ac6151a0917fe0c484e0800b1ed4002457780ea1d7a21ec43d0a0d13f61c58075095e0eda151c05f1acd00165f282130e722f6c56f805705462f9427e807500e22e3c59e85ff0b0e2f7c018800517da169c0788d38800b00145f2858717be0f5c5f1858317ce154c5ee8b8f0e722f6c1648b3d00ae0a8c2d784a10cee1a9c6d881c90b4609142ea81ed0aee18022ffcbdd15be0a8c27e8075171e1ce45ed82c900e22cf402b81c917ca16bc00283b90ba21864317863517d22f9c2d182450baa17fc0f644fd97ba2b7c5f282a3000a13f45f5868717da151c5f183d717be37342bc44fd854600141dc8be50b5e16146e685d08547368c151800517c20f045ef8be50772161c00e800d074111262018506888b111427e844885470a8c3dac21117c91ec63e187b08def061469142a397c200145f282a317c60f2c37b42a397ca0a8c37bc21315bd0a8e5f0873917b6018c5ee800507722f941e08dab17be161c1f98b7b054605c459e86f70ba216b45f6808b0e221f3c37080f101011bde2d4806303921864317863517d22f9c12285d503d617fe2ff85778e361d043da43f38b0e35da151cbe10e722f6c5f2800507822f7c2c38bdd1b56018c1dc8b7b02e20a8c2d68bed01161c443e786e101020fcc1c4804907410a8e5f0873917b60a8c5c78be5000a0f045ef858717ba36ac03183b90ba20a04138862f0c6a2fa45f385d50aee02046a983f28aef16a403181c907061b8c37487d10f221e8438c808b1b6e2fb416384a50cfa18ec31f854d0aee2faa151cbe5000a0f045ef858717ba36ac2d480631b7e059c38987d10dee35dc5bd8d67021a123c5f68db50546049235fc6bf1a8f149c29f473984062f92041c7d70e720ca2002cbe5000a020c108807500d601dc56f805100e22cf45ed8bdd171e059c1648d470b4e168c5f68be90c5e))) (q (ReplayFast.packedGroup 6 0x355c51b82f90e0e076a020c041007e00f45f88b8d16661e443ab82551a162f9e1078c248f5b083c398c695184910d61dc83e7189631bc30f87a085b30b643d6814085371b8c370870f1946076c0ec81eb0ea20d1414d821906b217e439882d282e7015c0b94431886213e421a47ad83de054a0b0c7ad0f2104fe0868161027d2f962dd8cfc97c7044467a4be185160aea5efc5dd17bb02ac10f4bdb8a2a1f425c7c4131a212dee27e877308c12d861b6833c967b10a41cf4b2d80be1bda593c3a90c3e0aca56fc0090f2128de68984fc929315bc31085c88f2300d43c848bb8c7e133a2d2c7510b4a0eaa3ebc54f1a391f4e0d388ba8fa30d240d047cf8592355a3e5c28d02391f0e31685d08d9b16b436647c18592026c44947bd8b1a137a3dac06b0ed51ece2c38d948f5f105468a47ad99a21e823d1c59d03d51e862b985c88f3b16d41cd479b8c3e09144a44791882a34423c7c0bd004d1e3629a85068f17144c1a681a28f13144c0cf477b8a2214fa3bac24501ba35c40f547718a4a19523b7c5bd07351dae2d7839a81b30364369425b9a1a149412d47658b4e34ca3b0c3891a2d1d662dd8d488ea7015469c474f80ae35aa3a0c1cd16c1081e2d082068c571764315473d839e33aa39dc6a50a0d1cd61c48d8a8b63018c2d8472f80c636fa396c6311851071e0e38d008e37145466141d7838e075a0edc1c703b506ae0cb81aa83d307240f443ab87060eaa0f5c1c903d51aa634f86a88d5f1a7c35746ab8d3e1aaa1d6c38307591ab634f86ac8e231d3c39a47058f3a1e6a37ec79d0ee11bae3a086ea80171e4400546f58f221d82379c7bd0edd1bb63de86f2821f1f2c08746e98f961d9236cc7cb0e5918d63e986348bf31f4c2fc46d78fa61daa31ec7d70c79175e3eb85d68c931f5c32446d58fae1cba368c7c30ee91aee3e187048d731f44376463d8f8218f22ebc7af0bad15363d1854c89e71e34279465f8f1e13ca324c78909e518d63c584f286531cf419445f98e760ca2087c6f5021d002e36b800a8bc7162c6c745d38ac217b22e2c0631b6d170e0e68d5a89fb018c63c447187121b52212c3891a0509860378260876f1a8c324421f83a2087a1d3c6a10d710e8e35086ba83cb07340f2439d87120e721cfc38907450e6e1c583b6852b074c14a438f871e11c219ac389073d0b762968634840b16e427e41ed86da10920a0c07719c101a619c833505d100160028be103da018c16e8bda800b01a4102839b000a2f8c0c18140873701a41f78be3000b081400286950d121a3c5ee8bed17d612bc67d4205840a2f740348b8f000a0e9c030839b17c115f627c8446874f07b4034820517ba00141cdc39b0afa2f8a1cdcd93040b01a410283a7000a2f741cd8b8f17b62f74002805f03da01a42becd2305df0fbc1c584a105dd140627a825b89f2110a0f6c00503da2f8c34a83a717b907b612d8be100d2001451b818703da0ee41df8bdf0712361c36a8beb09c2138c28886830a462fb424c844883db096c0348be105ba2f6c0f68da489171d0438d41ed8a0200142cd83830d221a2c5f58bed17de18fc6e08be703da2e3c37b871b0e821d8c3d683ab0b92121c30d84cf17d107b62808069030e00142cd8067022212940f684cf0f9e2fa43d2848a83db07241c187110eb207b41d582c7090e05522a4c111004e032c28a84070865140603480050ada15cc67f44df880610ca12dc3a704b5133e2d98dc6874f083c03443a18b361b4212dc25b074d0e6e34a8be284b72f740028be100d2096c1df8bdf1b0e35e212dcbdd000a2f842cd825b171e0b745ed81c90d162fb46c681ed058e00143488beb0c7e12946b283978a9e194216ec20100d1096e5bd8bdd17c201a412d820117b50ace6cb85c884b700142cd80690b621bdc3488bed0e362fac3a08d870f5a2f7c2b980391b4237045f342398a0212da0e0c403088101a656f800504720ee41ec83cd07c22f7c5f08be3071201a4028805700aa2f6c5c785bd1add01a656f800504720f645ef838907c22f8c1e68be1077228dc12d80690312013436a83a10aa6153c2c88beb038212845f241c19966137a034c25b15be001411c83e117c60f345f083b900d206140a0c4a309c101a656f8b7b005a096c002823907c22f8c1e68be1171e04340af8069090e12845f682b302821bf43d987171ad23502034cadf047200141ec8bdf07120f845f183cd17c20ee42e285c300d22fb43418beb0b22369c26e83a1076e1494008855b08e20e6a034c389000a16e41db807100ee2cf45ed81c10e221f3c370808100d203bc2c6857d164d07060e481ed03d60b1c12281c084b708e41dc8adf000a0f645ef83cd17c20f845f1825b17b90b6e3e9877a84b70e2400286910d162fac5f68da7094216e41db423995be133c5ed8057099e2f6c16e854905b6096c5f18adf000a1a243478bed17d612bc31f8b8f072e2dec6be8b2d17be15cc018823917ce162c32944cf83fe15221cbc005005a05cc37187d10ea60e5c6e28bde8917186c2e44397870215cc6c442dd8a920b6c243825b17c62b7c0028be10706166c02c83ab0eb61d643e887cf0ea61b843478beb02e62dec002868917da2cb45ef85730062021c267839685b7152412d8be315be0014344868f17da2fac5f7863f05b62f6c2ce805709162e3c16e86d911ba) (q (ReplayFast.packedGroup 6 0x10463f803516360004085c3df18dd000601a8b1b0002014c5b680a900ae3014028810304ae03aa000c119008231fc0858bf10aea00046428599006a2c6c23180868233010463f810b17e215d4642859902be0464231cd750f5610f62e482d98c3e31ba0afc15b08c6318401a8b1b00aa015c5e88c0502ee05d463b8c2509460b6208cc001006a2c6c3af80848217000401a8b1b0e9e2e340858b6d00a604640438171024b0824612411982162cf45b6410b8206011c2318c610716073403880a9004e042c3a78b8d000200d458d8aad087208d46a78515085a10f42e18119052e2f4402a815f010e049437c86e68e9f011c2318c610716073463c8b6d00e202a4013811508c61d3c630475f8ebe31ba63cc0351636014c0008b3d183f03c40424b3d806a2c6c029804118fe32143708ca303f2301406ec2450f4500062318c61008231fc642803516362ab40008029000600bc018802d17e2312c5c68c6f0ebe2cf45b681f9180a091406e8d710f452cf62ca80a900e233c408a8b3d08791d7e01a80fd1635118e642804118fe166401a8b1b00b21d7c07683a91a4e1d74014802f00621b445f88c4b0b2a31bc30f84628ebf00d458d8059190a010463f8599183e00a40248047008a312c5f88b8d0ae61d7c1594c2982be021a3afc035163601646148d750ebd30a60208c7f191618642b987190e1a00e40e38c2504420df414281ff047e1e8c6024c1f98de00d458d8059190a010463f85990c3e2c9c07e83a90ada15cc3ae8c4b0da2118e231840d073d2f9e10488d918492c9e2cc8b268eeb01346c2476187d23652384c03516360f741e9870918ed1d3e556819b087b10e421e457f854215fa2a4c5850ba10106642803516362f9c3a78b330422080c6128c050b461d840208b6d014e03bc3ba4041877200d458d854918c201c43b5848718de0f4c1ee8c4b18ee0fcc2bb804117191d866378c85040630142d18211184a08345f8803516361d3c599802b17ce03e460f8bef010a34dc63086e317a2336c2bb87af18ee312c0bd85870ec20654470457f8afe076a60fc3b9006a2c6c3a78b3300562f9c64280f9010a1b8c66d87af183e312a3d7c5810f5d307e1f48c610b4316845f7c02b01f2349a5f5c28b05d52fa62bb819497cf00d458d805715bf080c60247c382ee31da3a7c035163631bc3a783b907a6312c02487b28e9f32141018c050b4600d458d8057041a2fc40178211184a31bc3e18b6d020602a43a788d9010e1b8465182a317a201b407548d9806a05d458d474f806a2c6c11f81750e9d1f3e07e80848f87168c02b80f3048a021469a81ea8f5b15dc63b47579a8a321a2a4c03516360f1c63742b385660ea2279cd1519a2172223cc1db052e17ca01cc039053e076a151c05f05921d4212ac77d09e504760a2811c824300ec2c08101053e1d5c12a81da820311e431d40b58b561f0a01ac0350f9d02963188c8a806f0df46454035806a0a8c63b4035816a00d45b6805b039204045c6803707ea0fbc1fc8c4b18c231bc63f8381007215cc27e875b19b61c3c68887910c761034599803d020e152406980a50da60484105879b83b62fc22a4c221046a122e0e38bf0806f2f9c0808b8d006e041c05a816d0416026c5f8829f033a0d344684037841e309405a803516da016c0808b8d0426082c63f8bf10b3a342c2ba80370e0e1c343878ca30eaa1e9c5f786f70ea217246258bd105fa34540c1887108ae31ba05acc6f091631dc1ed80b48917084c1078c7f184a0f445f78c4a820300d45b6803f054631dc2458c61071601ac1f78db9020e084c100820f041631bc5998c7f180a30945f8805b0aea00cc08083d1189636146438d1d073a0a842ab854903b61eb45e841018916318403582a318ee0fbc1078c25040230141098c7f1b7231bc140826f006a2db43cd8c850f3a128c5e881650201122e24587ce8e130fcc625448b8b5200d45b6848b18de041c599805d0426083c1058c7f184a2fc41e2857500661c22245c2a318ee061c1008c05091636e41078067042630941768bd118fe23641e28c6e91b30b246d6448b854631dc1fa8c4b07f231fc01a8b6d00ba166c1dc83a90eb61d8c245870f0ae6083c1058c250b8a2fc417c803b03b51f061018c7e8547084c107873118fd040609a8201041e026c04f8c0505da309416488d8806b084c63f8101189600d41e88c6e80830a8c5e840358202312c1098c7f006a010463747ad994a1bda080c20f184a084c63f8bef17d500d601a80b5842631fa01acbe9070204042b98b33006a1eb463b81870316060c5c68c2517a204341008c0505da072402f86f70e26336c3698d15016a2b7c3e04be9820a01940518213040231fc602810116662fac56fc3ef18de2b7c63043eb8d2a31da080c105007a31bc0808201041e082c6028bf10b3a0fac62583d117d10fae61283eb07b631dc5f7cd870d22321a1f5c5750b3a309403285c90f4e1e943878a371a1631845c683eb1b0a36e460f4bed825e0d3428a81a097d300ec2ba85c90f4e336c3878d1503b210341108d728f9f08046024101820200f4032861f190a0804602843f18c20f145f480a3041e1eb46128c770f9e060c5e84be997d2312c1fa8beb8f5a31da5f4c61f190a0804602843f18c20f1463785730c3e3214107820b184a2fc421f803b18c2) (ReplayFast.packedGroup 6 0x42423140a596da00d458d80ef0056001c0928c0507e631dc0528c610b520f2c69340a5800e161c0268760800f0494602803516362db40298001171a00b414d8c2502e2029407680810dc6001c66d8bd1017215142d4859d18c231fc2bb8c770202312c3178578820300b41eb810081732db401a8b1b00a604946028b8d005a0a6c6128171014a03b4040800717a21b8468980b918fe04346258c6f07a613f46308577041a31dc0908bf0821b2e3401a8b1b005a2db414d8c25014a014c0b880ed010202e463f80010c5e161c00085ab0dc2344c37c40b9824a301414d8c25006a2c6c5b68053171a00b40b880a501da02043708d130dc61c3c6858bf10172312c027859518de0f7c27e83eb18c102e6637829b184a00d458d8b8d005a04946028b6d00a605c405280ed01020f642b98c8b0dc6336c31d847b190e1b8465187510e1e342c5f88757058e07ac11f8001155a1e4405c8b33008e2f7c24581e5055a0adc19e80d98d6a0dc2052cb8d006a2c6c14d8c2502e204940168b6d00a6075c1528c6f01e602043718cdb01b2029463f82170bba312c3c8848b1665029601a8b1b005a014c0b880f3010202943708d130dc61c3c00085ab041a2fc414f81db0ada1f0206ccb6d006a2c6c0298125180a2e34016829b184a05c463780f30102001c5e886e319b615142d4859d18c231fc2bb8c7707ba18f43e140078dc2001c65186e303920a8c164810d0a9607a406c813e8c7b177463f803516362e340168125180a0a6c6128b6d00a605c463780f301021b8468984fd18c20fa44388be9184a30145e882ed0592224a2eec03516362e340168125180a0a6c6128b6d00a605c463780f301021b8468986e30e1e0f7c68584fd17e231842ca804f07d5122e371870f19b600d458d802d091615b42c4875f07b231fa245c0470dc6000455681e5068e09b41068bdf18fe0ab4645837906790ab63878cdb006a2c6c01683d90ae61d7c31d81e508f60ab464342a584ea075e5c6803516360a6c6128171024a30140168b6d00a60a942a28c6f01e6020437186e10e1e328c0f5823f014a0a1411080b903ae2fc2052c0a5000102e601a8b1b171a00b414d8c2516da014c0b880f301021b8c35c8221046a2ccc05380b883af0a7c0eb42a598de2e3401a8b1b053630940b88125180a00b45b68053000203cc0408d750f560a9430c862f18fe16741ef85c8854b0a9463f803516362e340168125180a0a6c6128b6d00a605c407980810dc2328c371870f08ea08fc0f581e905922f4424585a907ba1eb4630448b853630940928c05006a2c6c5c6802d16da014c0b880f301021b8465186e30e1e0a9463f8475047e07a41648bd11a26336c27e8c610aee31dc0808c4b07d2226c10682f50f3511d6142820d044207645f842a5806a2c6c5c6802d024a301414d8c2516da014c0b880f301021b8465186e30e1e167468587a30ea22fc411f828505f20bec0ee888a853700d458d8b8d005a084463f8125180a0a9463b83e102e61b8c3878b6d00a61b84651859d0ea20b1c1798aa9155600dc1048bf10aea076c14d8297026a063c18d4463850a0824110848a859f2cf45b642a5806a2c6c5b680f1054900260048d14854b12e41088c7f024a30142ce803516360bcc01681c916da014c00085f51556118c04286e30dc2336c3878ca30f461d4412082430bba3184637879d059e11d462583e7054a175e2ba8738854b0bcc15285d7054e1ce22ebc035163600b40ed849717e10a9625c8035163600b45548aab190e1a642c887c51b2a020c0278bf1054a076a23ac3810ae618ec68a847b08ea103c34c87c50bae18f43cf479d96da084463f8035163600b40298125180a118c04282f30b3a1774630800115522aac5e8807509461e741f38c4b0ae60a6c39c410b821602125f7c4fd18c12cf601a80f116351f0e0808c4a8f83160462586f98ba200d458d805307d20ee437c475f8eae00e45f847578ada16542c9875718951d3e024839c87d70fac373c3e71b2917760168d26893b1654027839e887b087c19e44358bba087a092c7c116da00d458d8125021600d458d805303f22fc40178c1e82bf00c40434125824a07e45f84125806a2c6c2ba802f0dc61c3c0ed829703fe30942bf85f3190d010608a838e800332140208c7f02be04945f880010aea166421e4001893a2f440af8001166632140208c7f0b3200d458d87ab1aea0b645b6806d0ebe00d458d80011666057c3d58d750dcd0b6601580531b950496642804118fe0b640928c770e9e35d43d5815f00022ccc642804118fe166401a8b1b0f421724625856d18de013c5f7843518c10496020812518fd1d3e24e8bd102be00045998c85008231fc2cc803516361d3c028875f80ae03dc02c8c0501123184637861f02c2312c3e184a307ce1dba3a7c15f006a2c6c0008b330dcf00ac07b8084893b057c01a8b1b00022ccc01580551b021b9c5f88035163601540af8001166632140208c7f0b321b8c6ba8cdb0f5631bc5f7849d0f2231842b68c4b009e1d3c612869518ee10d621a8d948e9f1b9c39cc20917e1049634a81248df30ea463046e7806a2c6c02a815f00022ccc642804118fe15d4637849d8056166407c861f0e72021224bc595009e3652231c03502162c6a0afc035163601040858c7e8233127424b85068003)))) (q (q (ReplayFast.packedGroup 6 0x53e08f813f8a261f42092c66b0d5504861ae86650d55043e3c387de821b03240d1410b8a26334a077c5130345036e1b2830f06fd018606d80ef00c6018456740ef81b62b8402f8ad281b7015402b8059172d02ee02b83cb0b52021c69283aa814b0fc43da40378b0a161c6244035808a04ca014c19b0a0d000e0368c9c800302ec052803516360004014802f00622fc462585891b29000606d8001000610fc6308035163631bc1e380370f9d036e0008003087e318401a8b1b18de0f1c07780a4817702941dc80bb07d2318406d80ef8dc2344c27e8ade81b731bc1dc8037006a2c6c3e780a5006a2c6c017820d17e103662d481ea81770ee401a8b1b189600c40528211184a000c1018c05006e000401a8b1b087e318427e87630dd6236404340378002000c01a8037163502960018001006a2c6c052803780b200da052c003000200dc01a8b1b017600a40188c4b005a2e340158b33014a2fc42ca80d9055e034424e40d9814a2fc42ca8c7f184a1a4464382b9046a0792068c0d103c902ee01a8b1b18fe0f342cd80a517e2350c01a8b1b17ce021a052c035163631fc05d8c61079a166c01780a48177000c21f8000814f03dc04440a5814a31ba004c4570011029607e8d26806f10fc6304007890e0b1c2d24003806a2c6c0018c4b006202945b68053059e02143718cdb014e001c01b818918ee043431d817f17a2069c0ad86e50d76132c0e14037814e029401a8b1b16da014c0018c4b00620b3c04286e11946049460280bb0ea20b1c06c8c7f0ae6036c01b831a81b7029c052803516362db40298003189600c416780850dc61c3c0038297055e1e6a06cc211014d02ee0538125180a16741088c7e814f029401a8b1b16da014c0018c4b00620b3c04286e119461b8c3878cdb0702001c08f8125180a07240008aa9155a2aac61280bb01b2036c16382ed05d20a443a885c503d2043c09a8287051615142ce8c61047e0904121863b18fe0e2c03a85770c5e11d40998c770202012c2398b3317e2029c0ed829d0215036e06d80ef000e036c612815b030231dc08782cf014a00d458d8b6d00a6000c6258031010a1b9435d86e319b6043431d84cb05f60712087c007014a00d458d8b6d00a6000c6258031059e0214371818118ee043408880d9017630943708ca30e1e04946028001155a17140f4869518c208fc63f838b00ea18bc23a8109020301140cc8cc10f1d036e61280a5006a2c6c5b680530006312c01882cf010a1b846518125180a2f4439782c90dee318463f80db184a04946028bd1059200d458d81670fa62db206ccc25006a2c6c5b68125180a03640ba8101021e2f4416487d2821f03640778101806a2c6c06c80a516da014c0018c4b00620b3c04286e11946001c0928c0500020b1c176836b06da1d442e281110b2e16746308c7f00ea18bc0a88617075e15442e840d9984a029401a8b1b16da014c0018c4b00620b3c04286e11946049460280d917a20bb439782c90dee318463f80db834e064c1f6890281b302ec61280a5006a2c6c5b680530006312c01882cf010a1b8465186e319b6001c0928c050002060463b8477190e036c645825d0c62036435a82c70ea21a542cb8c7f0c2e161467240d98002322c12e80d881df001c08880a5006a2c6c5b680530006312c01882cf010a1b846898125180a053c0a98075090e31842d483aa81b70434052803516362db40298003189600c416780850dc61c3c06d8006817700d458d8c2502ea0dcc0528b6d00a6000c6258031059e021437286bb04fa02ec29781c481b70a5c07740bb806a2c6c6128175014a2db40298003189600c416780850dc2344c0038125180a02ec08880db10e213f463083b1075e054206dc007059e02ec01a8b1b184a02945b680530006312c01880850dc6336c0c08c77021a18ec08080da821b000c62585810ae62fc41068c7e82170ca408786d2820300d458d8003189600c40528b6d00a60b3c04286e319b611dc643870f000e132c17c888d01df076c15c8bf081b7132c25e8895029622c205dcc25024a30145b68bd105da0b240d388788173059c1648304814b00d458d800318960f4c6374003800e0494602803516362db40298aa91556029405c8c7707e631fc0018bf1005e02ec59e810a817715d4017859d00a61b8c370870f1946071c0ed87a30ea20a241a282410486020c38e822a800704946028007009a02e463b83f318fe167401a8b1b16da014c2ca849d0dce36542068c61077231bc27e80f30eba1d8c6938b7b0dde1bac00180db0362022205cc00716da00d458d80bb18fe31bc0798709017102ee01a8b1b16da0f8407880b9817200d46dd8b1a817302ec63f80b90bae1cc205dc6e11a26001c0268125180a161c637870909fa1d8463040b99aea1eac3708ca3014a2ccc003804d024a301401a8b1b16da014c000859d07c21e8c2e4823f0d2a1a3c30c8c25190e322c2c88657073e156c2b08429084e185c3598640814b029463f8007009a02e401a8b1b16da03bc053802b00a60e7420680bb0dc6042a05dc035163600ac35c80ba81730494602803516362db41dc82d90dc2344c05c8c7707ce2fba05cc0a518fe0ee434a8c25024a301401a8b1b16da014c0528c7f0b3a0b643708ca303d608fc6ba87ab0dc61c3c01580b30bae172430c8c8b06fa) (q (ReplayFast.packedGroup 6 0x115c1b085fb038931e611a82ba8aa30d642a845b78b6e185a5a0c52d07460e9c3068aa8966b2d041668b3484cf18541334c77877e2bf2637c28b05cd0d2e1a58131019a0672630c5ad0d79312e1d785290881309601e80a2983f16b433c4c05871e141a5f8c36107e10aae155833c82ab019c0aa4bef8b661b4c33c4be986d20dfa274c06d09d12f9e28e831a97cb145426f4bd3851a044415d4bd18cea1af22a8c6650aa12f1e35089da96db181c5b64b978a5a181c46c46098c12129a5c6c50919612dee02380d296db14b41d14b6581d2368a59ecd53001a353a599c651057d2c9e0958131004d129e29684030a2a129c2204b1b8b261942570c40311b12aa63398aa888cf119c24a4407880a101c10f46438b7219f2253c6a11a0a141c2dc8643094e19f256fc1a115be068a4a0c35312812b7e02280d295a7068c0d080451a9d25061a88940959f0a3c19e4aad8aa6153c33e47d3871a1f4a555c0af043d2aa6337856a937b17d431242498bea0922302c3b10889180e30186050ad526e61a681a0936f14a422341c986c20722004c45d0011034602280d0914f0eec1d04871878a229a3f4c59d0fd11f0e1e587c288f7142c23d47bd878a2c9a3a0c04d0e810c6e1b0831a8f5f100c3de44bb8a2e12ea355c05910e105ce1f0817281bb015c06e403380661eba1aec5210d5504961ae8124936b149416b492f8a4a24ba4d9c51109bd036603180d8806f160c01b49b187ae36f24d7c4a517c922c62c888b08edf01dc3b745c3809e170a355c3630d55049628e8124931b149c1b683a68f7b1ef421742b7869e0ada064c0c9059d25be3678658925f144429c44bb897632d246cc8d9088d240e02682d891c314540d148d99aa601c422048d180ee0f9c250876e916301341cf48a780c62c9a44dc3d103d122561758140840f018c10341d9807616040ec4893803a34fa01cc5810071222e2c6804908560e7a3a9c5a70ea521e61ec81e890e30f041d447f7878207a23f5cd2d03b105861e881608fd315bc2e447238e461d222d0c3c70b411f561ea81e88fa70e2c220417182e20a7c46845ef8b0617bc2ac85d08573012c15c47cf8fd612ec3f447c380b205ec04347c1877607a23dcc177014d0eb637a83ac883310641ec8d148bcf345469480848897027c2e783fc87d3179c2f4856a863f1ccc3a342b985720fa2116c0c3004d08a6116831f045108e6294823908951ed661c8b070782313a3d6c1b70fed1e8e07183b508891b660f882ec83d307a448786d9035e23823cfc34d016603ba3cec11908851b6636c899c897f11a425f84808c830d8c32041e98db2243c0f4899d036e26e23cdc52d074d0fce17f83f28f2304bc1604763868611da373c2d919d9199e03884b687d3164c0f242cf869a1b9a0f4c6d903d22672152c51f06c611a4287864f07d109760f8838f0c860bb20f4c90f0366229c12e89bd054a243c16781b30ec6144c0eb83550eba056c29386bf0a7632f425c809b0be625bc49789bb136626dc0f48c1715de0ddc04487430e8e09bc37087270db6252c65181eb0d3a086433386690c3e093412480530ea11d8e3ae82ff12dd097612e8d4a8ec3144c0eb425d84ba243c1aa85210ec212e40bf866309ae26da0bfc6ab02fe07aa12ec90f06aa14843b082ff0d4e352c25c84d704ba26c43ed86630db607a434c47618eba25ba0f5c2ff03d51d7e3318428859f0c5c167475d8a2632c2167c311059d09764da825d13610b3e36c890f054a0b3c4ce81b30eba229c2898d0d0a26135c0c481850be6067c06585f112de24bc4c689b7135e07a409e85e5179d1d7648786d9059e26ea3abc0cb033d0b3e14082cf13391ce62888d608db31b6413f89ba8db3243c13e86d9114e06d44dc473186be086406b85fb0e611be629483b50ca91b6636c82ad137a0a94487827d125e229c136836312961be410c85fb01ae3282398c24d0e521f7437746578a420d8c3358656855b144c1a481a106d21b0c29382ad06fd1c861a3831506fd1c265e381a716c91be64de894b0def17ec377c3630a421ab229ec5270a79020e14c80828dcf04bc0ce46d9921e23840d6827d114d1b4e2ad8d9c8d73190c1c746b58a2618f2359c34706fd1abe0d38bd28d531a640bf86aa8caf04f43578641993606aa31ec6c31a8d18be2888ce28bbb144c67145d78a221afa210c42109de14ca2d2c349023e06722a8c5fb0d51152e28584cb0a6515160658cd489fb02cc23b448b86ca0c341bf447b8996120223bc219045511d6201842c87e7193c1a183f30e8a0ddc191832104560aa436c872087e71c7c39583f288e7182c072844688c70c5c0ca442988d212f424a44278a4614fa1f9c22b064e0aa2152c2a5121d02c620580b087e3147412e41c5838e189427781c50f71048628c812087d711a41f4c4bd0cc612043ea86aa86e3026c0c643298a2214ea18dc5fb0d5902c606f80b0860b150429d85270d910b662c68d94854b0a940db89b9021a0a94167c1b3114d0ade2898c93034201140608127004d0ab60c4853c854b09d44ce429d8a260682086c34f02190a6e36f87cc84bb198c35542438292090618c808f032507ae327869883d3193c4d941d789ae34320e4c5fb038d066e289819a821b144c08641c7999a1ab20e2c6d70841066e3628ce283331a640bfc6db0fb5) (ReplayFast.packedGroup 6 0x10c2408c0650145201e2d48d3c8fc30a9c5be47cb8f96229422688a88f97116c22a89ac8f87116422f88a28f3b144c0d2479b85ea0dda3b2c2ff05311d361b183f08e7f1a7c10c873f06351c761b181aa8d83147c64346b7805e1f0a189c35b06251ace01780048cfb14a43ce43eb8a3a0faa337c0630ec905fe1ab817e8cb30d844034643894613a231fc1b1101104a615e877505750476094811c8c47146428d85171231182607e80f5158d15f658680f116b9156e0398c9e8aa313fc2828446896714a425944e980ea0e6a271c5bd0ad5137600f801101a5130659381a085830b046a7411d88da0472231c5850b120af2024c049073910ee26084cb12250a3e286850b108501261a6813100920672146c28d06760a3c602442d8a2a10b2205c1cd039e085a19ac335002615aa063c0c7004d0476146811c8747003c00680ea872f0db43378d0085af1a841458b6085ab01b40378c6e84f7143448842738686206a073c2810a5a181c073834d0d820d2c2be8cae84d7156c1cb40e781ce1b0413d826b06960d341678caf09f22e5a129c4cb1229039e14080e6843f032c47040e781ce0dbc16a40e7843e0d34303852d0d42330435e80e7069a039407180df0fa609cc59389b9033a13dc27c80c504a6110401382050f95039e2968607043e0d343508cc10d7a0b5430480e901ce0b5c29783a309c6137409782cf094a034c01e8409862e06321d1c6c1043e0b5430480e7069604bc16780d3007a118a16bc34d15be13e412987d3051e18fc59382c316f6067216ac6c1069a181c57082cf069509ce1a6856115562b3a129cc4b0c86110210fc6070a5a0db41a686a105160cf412982d705aa111c27c8409043e08c40d1421f843e09cc56f42d5881610ea129c6070a5a0db435e862307460d343508cc105160cf405782530fa613a4095802700da01c40378c8f08820b9c55584f905aa32b21a5c52f117a15441a5462385160d34097830b057d15460d881bd10f513a6145834d06120afa1d1c131074610ec27c89b88877181c2968446874704c41b6834d0d420a2c19e800d001e094c07580c503390d2e43481b710dd0afe15f863f06950d9e17d886c8697329c599432385fa2242189c51f027a06aa16fc44f19350a661ab874d07e109361268476844f0d4c290869f0682086418d87d90fc21c7c2fc86df044e0a641bb42618c461f72126c3230e39077e14485f880430934076802103be0d3413088bd062e32c427a83a706660dbc1b3828484c30da418941df84c2083c0ef426184c222f4010824d0a5a26941d34261804209341b4879a8043008432c824c847b171c0f441ed8b26194a010c6b30042083c18b81df8be6025c58f80fd18e5025e681897680431acc12680ed17d20a1404b8ce50041025e1a7812f03ba20440ce879105760d2c060863f0ca2074c145828d0a9e009c33e808f02920632010c24d17d200845a884350cde025c1068ceb167e2dcc1508967022f06cc47f4097849a1acc0768be9050a008442e8b51086a07b404b80a10be613745a34097849a0d3c350836d19822d040ef821704020b7c5648231164203e45af402181da09343598be9050a0d3c35080211a2214b41d186b7087e10ec306885d192a17cc2a8843503da19bc554826109d2025c1c781df0b06173419e823d09ba045c01481908aa309345f48550812f03b401086a1058e07b4554826103be085c050809700ca13741ce8d5318222cac6078c21105e0efc605426184c20b8a1d1c24d0a5a1acc5f483a3134b0db421a8551934a15425f4c34917d12fde0108c790ad520be5fb8d57181d204640881b3105d0b86066812d0339045e17081169a23007c00c80ea98f3224c01180ea89d30ce427482e6822f045c14ac645052909364ed824d134e30660d9891c95e314540968d10934b306422e80fd03d202845784551934a06cc48d424d84ea09321b3c12f18f20b3a126c6b306321acc4ec8937123a0d8c1a480db06fe0d9c4a985fb0432035c12687290fba1542359c8ef035a2472189c3130d65345e1a082a89a23033c0cf4d0f802e3092667c5b91a3511f6234839308f917e610c83450bf132ce66785d919f50c9e4e189370bca2762010c021003603aa17bc669097a1a62123c327050e32cc12342d385ee0b4a681c64f1395191e323846d052910d6681843512cd340e17f82f91309340614982e899ff13d42be4cfd8bf6195a67dc54f0c2d0a4614882ea8aa3276c4a989950aa227625e8c36d17a133ce2d7856a99e312f40f5443585f6256a191cc990635098e19c826284cb097c142424f84ca10d2112c32705320892041c0830449092e1278323049533ae2c2865299cb254c06b891c844f0d0c1134ce18aea076a00bc017001a034a253c615094d1f362c585ec8e231c443e64ccd8b7619f2131c6b104c5188e36e86228c2714ac35e458f8b1e17b2131c26305d1183e30786130ad52b3e3518ace8583011402382c095c314b457088d909f2102c56f4435815e10d2661c63f1992194265ec10f092132d623685069967079c173424983ce0922653c2bb0b260afa570c52d0c0e2b82652c65515bd328620580d298ff0da463f472186d21b043904c9d86c217ec1264c9b8b8e18a2645c5b90cf1321e3348469097a04f424a4c858b7619e263fc6c116d931862d58c60838b))) (q (ReplayFast.packedGroup 6 0x7b40b4820b009e08dc4f0817313c907760818d4e82e7082c15989e70d2a27ac25181730d461a840ee42b38b3a082c1df868b13ee0acc34a87a10d2227ac2df89f513f2129445d89f285670efc03183a0846f013c0f681690d461a54345869116361a8c3508843152e2ae455d8a4d094a133c02b8677156616e454187bd1519029e34a8691152d013e2ca81ed0d46013c34886511499013e11b80a711c216540f686a3056616cc3288595009e0e7c1d5869115190eae1e68a370f4a1a44559861f0b421fa4501842b154d0ace053823703da0acc58f85950d461942159c3cd1b5108de2ca81ed0d461944105869113e9029e2ca8389041607b4352850509fe13ec0e680a713ce333c0b9c68b13ed029e053817314fe163c31b8a8682e7029c0f6859507121a9428284ff09f6073466780dd0b1e18dc55440dd8d160002053c1ed014e106427f8595039a0e2427d86a50a0a333c34588a51531029e0f6823711c2165c0b48a4700ae1a2c54285b315020acc3d287ab194635d43a880dd058e282403683ab14f60f840bd8173014e285c4ff856f846a1d021d5c6a1094a19ea159c9a50fd108de47086190b1e08dc53f861b150216cc48c423791c216541c486a50a0a13fc27d81cd199e16d43458ab50c3600020f6c1690416278c52181ed14a6238411b8a550b5e16d452d8a61075623842da8a610b5e296c03a804f0712073415987a50f56328c6ba80dd140e106452c83e102e62854088802701521ee44fe441987ce125a159c8e10b5e296c4d282b2846f08dc1068a5a846f082c4f18a4300ae0f3411b83a105650b1601580f901090ace3f48a5f0b1e18dc53341ed948607b452a820d14b615cc10589e3078216a402b82b3046f18642c78a5f0c42295a0f6c6a50d4607341c581ed14b6162467941ed948605a410589e303da29942d3838b07b208dc2da8a61058a1e841d5c6190c36163c52f42c587b200c402b87ab1aea021407e8a56846f1a9435181cd0ad6078c2b741ed8d461a8425781dd8b7219da0b4c20b0d460cdc350833b05ce083416289e31486296c51180570b3a08dc532841903ba294c1d587ab03da35d452a815f0b7205a434084a114b10eae35186a10f4218642c78cc70dea297a0f6c59d00ae1e943d58ca31a2635d42e283ab0272057a0eec8e10b66298427f81cd071213ec35285050b2a333c52a820d14b61a8c2e18a630b6207740f645c38ae221c452b45b18b860cc419d82b9057d10661ec83cd14a629542dc88e0846f082c16289e31486015c511820d14b635fc38c8d75046e10641dc83d9092e294a20cc68314c60ae450a802d185108de10682c514b6290c5118d7f19461e942ce820b13c608dc20c8a5f07be25222b7c6a30d0607b45314419841a0b1452d8a43144635fc3898cdb0416278c11b823514be27f420c8a53134a15bc5218a231afe328c3d2865b0b3a16c42e488a90deb186c5304419805615bc20c42c5841a0b1437a89ad149628a402b867f02ce1c646ba8a0514de00c40438a1387a62a2a502c20d0d4616544fdc6870ca22a824d6c68b0589163e352858e915316d44708a6a8deb0834105868b13d916fe35286190c3627c42c7c2370b1d0b16106833b066e0b9c10586a30d420b142df8c8b13ed16fe1c586a50a0a1a8c27f84fb0d4207342df8a4b1442293c02a81670b72333c47086810b2629142508a4d02be292445486e28b7f015c2df85b9154628c459681670e3235d40af8a750dea26961dc849682bf0f640af45bf80ae0e2c35286a30d420734470856b0b2616fc58f868109421a8c27f86a10a0619e425a45bf8b7e1a8c3508a29154629bc55081670d0200c404384a10dc62a4c454ccdb136116fe35186a10b7e2a8c537868107ae128454945bf8d461a841f083d914ea29b4255c4a10d010b16106833b066e0b9c10584ab11c20b1443485bf0e2f0f341ec8a688b7f082c59f89e6858b018435186a1058a19e44fb42c58e2e0b142df47178d461a8433c8a30858b0b240b382c50e5e2cb453e42c58d461a8438b8719058a35d46c18087090e00c43408a748b7f1a8c35089a48957082c030820d06760cdc17386a10b2e16fc52589e11442291c52783cd11521b8468984ab075522a60b383cd014e021c4fd802d046a284c15c88a88b7f082c030820d0b7e16cc55189f714622a141e68b2d02ce1c646ba86f5814e021c3488a05005a2ae411a82b9143d16fe1058061041a0cec19b82e70b7e1bd41648a290a9e1a8c3488651145d1bd62cb820d04161d4438b8719058a35d437a89ad090e2d4453e8a2513ce059c6c183b907b2125c5344b5184160eac1dc8b3f079a2d1e24b8868967f0ee410589ed077e125c4f24b3394ee0f044fc45b19486288c52a85b114c92cae59589e5079629a2595c3bd07ae279a593c6a30d42307a570cae114da0f445444b2194b20f2452a48a39146299458fc6911571228e34588a295c30f541ed8a6a95931a2c52b4ac78d16294a554ca670d162af2436c8a510d929ce53983c507a229a2539ca79077e29aa436c86d14b126b6350867a934b19e452749198d162a12489c4a30306054a470c6a50d4607341c485950ad522f62c98687154122a63488a4c914b1a543448a6491471a0c531486d8d162a62434ca7d14de0f044f648438ae615c4539482f916e179445544318196) (q (ReplayFast.packedGroup 6 0xb9c0a68075150e1714389870f0afe2aec366856319c22a920f9c1f100ed036619b833b05d201cc175407794ce001c4fc86a50d4613fc28180d900ee01cc5438a330b662af425b82cd091e262c0f98b33079a224c2c38aa48b671a8c3508c8481b316fc55e80d902f62a1a06cca5114ce141427f83a50b52036438c82a3146601b422140d994a216a42df8abd14ce011c520800713f200bc35186a11aea1adc54d85c3157615fc3838ca301b20a8c519806d094a284434082450b662ada2e1c6a1198516fe528805114ce011c520800713f200bc165808b0e261c3c2bf8abb0b7e01d454385c31aad16fe53380471482001c4fc802f14a2014404587130e1e15fc55d87191aea28cc2d081670102170c2df8a868b87369c59945bf80e228440798a9082e71a8c19b86a106760ba417385ad02e5159e35185fc8ac7011c5208297054217cc55d455d807e019c0be80a28aab153c33b400794ce15541098aa515522a44003820114a1001e00386951535001e0238a410aea0bbc5438871156e16cc00345559522084c55283c507b62a1c54d82ef1551129e20185250c2a341425389b5088219cc33a80e90735150e28980cb0e2e100c28cc433120633b2225c3690c2508e61d98238818f1a8436440bf802a02fc06343fb802a03143c743e1802235b2147cc150d0e31b200ac28f002905fe331817e802b217400a87bc87931df43b643c38d92338a1c5c36507150efe1838cf6802b09d400a438b860e2faa0eec3150f2100761b0873e802b005400e85630aba15541c5856704da077200ac545002907765fb8444802b0e2c00e84450a86334c00a81dc871b0f840f44389878a0f7c579428f803a1902075c3d303d100761e486310039008e0c381a0803b00742ee885c803b0f24305868b051e17d41df8389078614641c5801d071a008c22580eb0fbe110c38285290a661eb421d43c387f60f0c31f43fb85060f221e1c68b051e0f2430583bf071214642fa844b0fbe1c1429983c309720fea225c6ef0cb21ab21e1c53303d212e41e143bf877e0f242df844d089607a22dfc3bf0d160f2414187c2877f1fc434581b50b850e261c483c908960f242df87ca87130f242df868b109a2104226873507920e2c1c483bf0c5a310462c83c1161d1cd61e485bf0e6a200c0d888188e6b0f242df809b0f951a2e39a87ce87931d5c3dc83c90f7a2172341c68b0d06320c3438c208d071a0c3488c2c8d1730ac646868b19011ee613e87b88f9f205c0da87f08f731ee43abc55d0ac6185c1c5838d0eae149412f84428eaf15742b1861710ba09bc3ab43e187c221a23e5c7f5036a20623abc26d0ead1eb628c81b50dde1f3c2db47578eae1f2a31fc63f0f5a1fe231fc1bd0c7d1f2e3f281b510111f0e41581b710151ef640b81b710691ee6296838b003a0e340118d1f08811e863e584530f850efe1c583890f421ed41df87ab879a2bd23d0c38b071230bc1ec8c4e8eaf06fc0db87e281cf039c5b645bf87160e3429685be8e83193c65b4735871a0e2428a80cb085d1c5e28a87568deb136c0f445b98f2a14ca2dbcd070a650fee1c5838907f50f2628985b887870f242db86f504260f0a1e4c6f5079e0f541de85b70716084c62743c387160e241e18c3307b630ba1e1c3c9078630e237ac5b707121c5c10986f48e2f0e2c1c48c310b6e084c62d83d118991bd637a8c37077e318a37ac3c50776310a355c52b0a0d16de2db838b07121aac57b8aff07762c12355c38b07121aac1e383d318611aae1c58389186e0f04626441188221922320c5250fa517ae29285068b6f16dc1c583890bd50f661ec8c768bd717ac57983c315e917ae1e783bd15f916de1eb85b687f702741fd444b87160e2422545c38fc6115440545bf8c0e11022dcc6a10a4e32e22dbc38b07120f741e58c2e810b014c07983df0109168602a85a08b63016401787ea8b4f15d42e445a1805e059c04345978bb233ec2f545938b721cd2271ca670d2a2a92258c69109c62a5a244c4ff0a0612c44f089f713ce27ac16584891315037606e8a9c8b1f27d4341868f13ee05a44f5456f951a1a0c3478a8f02d22a2202ec05d1b5512fe5c78cd10b3618843d0425588d2095425f44e38d1e1a5453144ab836a21da12cc6a50d4209642db442b954a1a0c55d44199a261aaa1f0c71713ce0efc4f243ab9a4227a41e68a78874329f453783bb15150e7e1ed83c314f908de35186a10b7212aa053c0a714c61a3c52c42078d4a1a8c1c584e283db1a34549404783f2011a0f2c6a30d4216ec33b40478412011a0b4c6a30d4205a20bdc6a30d42322a0b4c5b9094219da05dc3d914d5013e5098a6e808f083402781ed02d21a9435186a1039a011c05d838b0ad6164c550817b095e19da0bdc687154502ee106804f008e238452581ed041629f44348007154622f41cf4047846e013c1068a4b00ae07b40b486a10b2e15742a7839f0b7216cc53e8a9f017619ec16387510e3235d40238a01005603dc105808507722d1a023ca9f14fa011c11a81e502f6282c10383c7151505ee19884fb039a01b405484c08177121c2528a9302f60f2c05d8207006200ac0168a0b14de280450d806d0add0e7e027820d03da2a8c35189fa85670d742908640846f013c105820d13d905ce2528676800f16a403186a30d4219dc0038678809f) (ReplayFast.packedGroup 6 0x2ec02381670d2a28d20b3c04f02aa008c05d8007039e081c34a856d14a600ec0b381690c6e18c452f8a5714c2104c2cc84f282d326ec0b3c61904b2298430d868f14be162c53141558176008c02781550c96029a0aac1cf02aa29645908a6307aa081c2c88a5282ab1a5454b8ae1002a073c35286a30b2215ac2dd886c809f008c2e080bb008e085c05d802302aa07a400a8281066213ec5708043034606843ba804f0146049c6ca84710aae08b2027c06b009d055601180bb000e011c19886a1067605540b4816702e505a60b486a502e229645248a27165a1c4c66d870f1a1628643ba8a6d0076076411087cd02f72a545c78a8882e31a540b8804706760cc40b9c2bb0be505c63ba87d514a505a60238a350d2a28e20b3c03f02fa019a0aac0bb014e008a027c4b11641008e0118213009d031e52c82a1152d01de4b889270bca25e2027c023000e02ec027807713d6278c31c80470d460cc419b833b0406031c4fa8ceb0a920aec2d685af0eea0ba45958488818f27ac34989e280ef278c2b3820313ea05cc593868713ed013e01180070c7202ec101804f018e05cc2b3827d164e01dc5318a4d15722a3416580fd112d01de2b38077008e0cec19882bd02aa2a3c07e8d2e82ab00bc3438a4314ae03f43a98a230aee19bc52a4077808e28d451e8687147d013e01180070c7213fc27d86a100ed00e62c186330bd9008e02380bb0046085c0f489ed00720cd402781cf040e296c514816700aa011c51d802f066e0cec2c88aa10afe1c346ba808115160f740798a931416234412b88948073296c01c82050ede128c0f68aa28073011c51d89ed005e296c53e8059066a00e40ad80870dc61c3c2bf8aa102aa29bc2c0847882ab011c351833106761dd42c882bb0ca500e619a89ed071a011c198833b02aa00e43ba82bd19e900e60238a3b14b60cc419d82bb007105560238a3b14b60cc45e98111007305c450d4033806634a416240238176001c01181690402011c51d8a5b0d42292c0338011007e010c50d8a6f00721c1c6518d1302f605540c38aa30116018c3468a7d12262a4a0c3c487040a129453e8a93077a201a0bdca4b066e0cec16382e90b8a081453e406780ce028c140827d0d9105a60238a3b0176296c1988337067628a40b48297057a0aec3ba8a6f0402160401d82e71496017c0ed87071946022c3978aa302f629f20b4ca290046011c51d80bb14b6141419b84fb067605a4150829f1542286c3ba803f14de08041738a4b0592061c0518105020e2a2c5058a01085e069c20a8904830f00fc00c813282d3008c05d82011452296c19b833b05ce292c16481651199008e05d8a8b008e28ec52d833109fe0cdc27d833b004605f40c182bb14362a4c29d829f0a6225b41cf82051546080452582e90596256a011c007004618dc3188551153a2a2c0238a3b0a0a13ec032810504f209c46a98a01086603ec0b4402389fe07a451480bb1516011c51d8a5b066213ec19d818714de008c549853b032214c43ba82bd15420a8447f8975034e117450581051119008e19884fb0045061e5148a8b008e28ec52d8331066e0cec1c883cf07422a4c177818715460bac15d8a1b059a0a7c47d895d034e1174505810511110696051803f034902ee05d81e882d3105c11188808177001c10881ff008e0cc419d80bb14762a2c525837d07b6083c063833513da05a41e980fd005e2a8c537875307ae28a45508185094617fc50d82c302d60a9c140886a87b72a2c54983dd041e27b205dc20f07b60f5c05d83df07a2279205dc0bb13d10f6e1d5858f07be15ba1ebc6a31b850e8653983a0866b0eac54589ed078e29f2172c59b0b4d08561ef81e883e7193c0ed414d87ae07a203bc53b0d8d001e03b8aa50422001a03bc07713f2083c003407780ee2a1c06cc3cd03d101de00a86a50d46053403b8aa50b5e161c2b580131b2901de0a680d9153601dc55e85c103d22a441ef89f91b0e10aa0a6c1e914ee053455283d11521053653b814d13f20f4c548414d842a001a06cc077157a13fc19b833b0a0612e406c8a77029a28cc25a848d0ede294417882d113160f541eb8aa5014a27e20a6c0d914ee01dc55e80070d122a940a683d7042a27e20a6c01500ea01dc55e8689154a1dac2d784b90d4a1a8c27f84fb03e615ac29c814c83e716143428aba81b301dc06c85af03e62af206cc077157a03640f9c6891549036600a84b900ee2af400386a50d4613fc2818587112615ac19a839b125e12d40a6821501b10536350883d10721994268882702961fea03bc1e902d22a6c03b80d993f20f745484077800e01dc10a8aa480ef05a454d81e907b62a42003c00714ce01dc5938abd0d0e159c55d407794ce1a8455286911552330c55d400781b20534543876f000e2a942718aa909422a6a003c0d9039e053454382070b7a01dc53380471482001c4fc802f066e0cec2c28587157629dc2bf870d0eaa26c454d85470c860baa0a6c0d9029a080c552414d94ce011c520800713f200bc1e68575029a28cc2d086e30e1e158c0ed414d81b20b9455440d9858e299c0238a41000e27e401783370d420cec52882e905ce081454385c50e261c643878d750afe1adc55d8a9b0ac612940ed86cd0aea2a9203bca67008e290400389f9005e0cdc350833b00ee0b1c06c81f314a2))))) (q (q (q (ReplayFast.packedGroup 6 0x147432442eb85d60e3441643bf8c5e212a1c6c38d06b6053c42a86c3055a13840bd438d86b6213c0a78837071a20321d5c83b102a0e361b1838c87430d6c28e8521101d0e662e3869687071a7c1c38383070a14743318d7686b70e7c1cc835b0a8a21221ccc3ab0fdd0d6e1d0839f073212e4291814f0a261f4429f811f0d8a0d6c41b844f10a10d6e1c083870a1e11fc3bf86f306b621821d0c3bf07560e7c1cc84b907020e1c1c2851302161f44059811f07421f9c1e4c50f083a0f2423f43a1873e053c206834907420e0408685dd0d8a17c461d88610bca20721dfc39f075621242a287ee87570e6426b8815035a20021cfc2eb10650e662918d5886af1b14361886285d7144c175839910ce0d5c1c6885703ae0e7a175c2eb10920eac25c8d4c87570e7c1d587670dbe325440e83430eba209417f837706aa20521d5c3990756171c0a7838107060f8c22e85430fdd0ede63085d08757175c43043a188e21d3c3ce438d89860b12175cd4b071a218417581cf10cd0bae17584d7073f0e7c40a42eb89720bac42b439f835e20021c6c399071a214c2e383810706143c266835b07c61ba43b64399829e07a21c6c14f05850d6e0a7883b089e0e041c2841b083a17940598c9310390cd626a83338d921502175c357058b0e1c1c1866307e2147465e414f829e205215dc5130a7d0ade62586b11ac5053e0a78d4a853f144c166414f89b6200426a82b710ae12e428f829f035e335c3ed814f0a120aec416863d0e9a215215dc50f106621242a281ad0fdd053e0d782db07020e1c4298833029e11fa15bc4d5056e147c42b42b78f0612e442b829f870e0e0c09b849284e70d1c69d42678906139c24241d38c4e1eec377405585f60bf417c88ce808716a4021805483a30d0c1bb41cf8a261afa0e6c3331989004e29281c08007004c0014091802602420b9c01302e5021e0098086833f004c1fd40bf802602fa0b4c01302d1059e009816682ab004c0aa414180260502080c013020102ee00980ba818f004c06340278026009a02fc05f0b3d05e61b08b2e81cb0d3410f402584323272009c35b1062004c2ee833480270a7c13b829f0026155c2b282670bda006e0658be480270a7c13e829f04ee0a7c13386c901ca20c413386cf04ce067c15d82730a2634340e8832b069a006c1bb80130e89006e2af8557039e006c01281d3039a0bcc162821705d20b9c2e884a509b60542009c5131a1a099c0bc855f0aae004c01282b701661e2417585d10816062465642eb8026009426d813283a3099c0cf86c9053e144c68686a1057609cc0bc85650abe03bc66080b302061cb422281d108160bcc1bb8745056f1c7c40d8763103d07462af855707da1742072c0e503a1067e1ad8267056e0a7c0838013004a0d34175819f013604ca15bc29f020e04142b2855f034633fc39682b686b709f414f433590b206dc409426785020a7a0e8c1cf03a20dbc13342b789f6330214fc2b704fe0a7a15bc7ed056e20c214fc29f10bd0ade0d98812853f204c14f883103661fb214fc7ed053e21640da8812853f1fb4136827510360a7c1b28369102606b43ff875d056d0a7e13687ed053e21941a48334853f207c2b2855f0aae15a435385fb0c2e2fdc40980d7141a0a7a172c3cd05c9098e1b68262802b145400a433b87a20f62190c365077d01761e2805c863b148438e42478642091a113c197044d05a61a68168844b0c74112414186da0502149c293076d0cd60e881d30d420da419e42ef86de0cf2175c5130d9d0b4e26d8d0c81531604054428985ea0a2468b42cd89aa3432130c2610ddd0b1617f82fb10410b0e22781e885770d541a98804856f219441188131052207c29083450512065c00e41799036217c2f2884682ef0f44279416f856e05bc0bb817915950ade15b8ae902da2b3215bc17502d62dfa153c4a709b6353214fc349198109e614482d284b3096460d868518450966343868d18e9095e4178882846f14a41d78654845b04f417c866906b632aa111c3410ec9081e32783ea83db193c2404191875e12ca0c3c5270d860da41d3417b8a2614f2043c6110c1a021a019c3d30065026602980f102ea0202048c0990122009a054c03107a6015c2f340038152011400141738bb216d404341718c1215f200ac399019e10ba001c015000505a600a84c082cf00543074155802a180a0a0c0151681040600a8b64818f005415b40bb802a0fa2053c0150201021e00a856a804f005401340678d8e0082027c5a900c6002445385a680871064370402383022f8a003c0070176008c02780a703d2170402383370676010c033820505d2244c10b406780860cdc19d82e7046e019c1eb8087018e0f4456440c787ae2b1a033c043066e0cec17382371145010e19d83ab0b820e846c38043066e1a8403382e711461a8c35080c680cf060c03340c78fae19e2053c1e9000e02ec011804f014e08041d540a78b7a1dbc19d83370c86128417581410d4209b413886c8810f29d41e88a8e809f008c05d86a5009e073c063886d014e164c0b44055805e015404340c782aa013c0e780230176011c0b38a3914b229b40b48207018e1b8c4368205144e168410089ea818f011c51c803b0aea336c38781db018e162c0bd4167809e008c05d816702d31a8c27f86a10a061d6443641678046) (q (ReplayFast.packedGroup 6 0x269c0d7891c82a301d40a8430984ee0a042f8426788d21e14360422792ce06bc47f41c986de0c7c11640158196100c00a851883870d0c18441998d821c0418941418cc606645f840899386269c0e4891b04ee07240a086a70d9601642f8832701362c7419385f101da070c35d86e501110726137814100b2276413b81c883bf038c01341c98d4e1b2c34f85f1064e077c0cb81c883bf14841888c2706ea0bfc4a9893712ee077c12641418282269a0f1c10319fd050613b89db13b225bc19385f1028201620efc0b3059d05063678ab1155e05040e4c94103be10d40e4897683bf0c5c61382fb132907264a983410f921d1449b81df1329050604d8b1d01da0c4461382ff028215b44bb81e317e600bc0ed870d1aea0226044844f18e1037617f87c880b323bc0e482270336016428980dd059a07a435a88e9117e2394439845d0b8e074c1334059851a144c06e8487059a21dc0f4813f021602cc228811f11e223ac46287fd00b2171c24181d304d2232a0e9c5fb03a50a3635a88f281bb066c473851319c6144c085813f0d6a149413a8045069217c456f84dd015602b4099828d01ba120c47840dd86f20df4567833d05560af43288a5f04d6161433b80dc84cf09b4464422784fa0726113828111de099c0e443ad8da60e3a133c10d044d053e3a6866309861f6c36d839880b3171c1c984cd083e1da43b68c990dd21df41ae86ef07c60f9413386610cba17dc02c864d075a053a15bc2cd09aa13dc27c82b70a81071622b81c486130c2423b41c9844e0724477443d8a1e081a0e4c1c904de232a0e4c8e70392089e46f88c5036621da0e4c1c911e2237c46388c509060d0c2908227049a1e7c46a43098e4610f20e4c8f30612072447888df118e236c241835306860bec1bb8745069a1c7c27e80ee861308fc18481c983922352184c36d0a4e1a8414583090a260d344dc840f01de0cf409581f117ba2f7c1cb85df08160e3c39d41c991e2237c463848302ae0bfc3e487450e921c7c16d86dd0a2611dc16f80b303d21e2408f82cd11d6072447644238166108a207c34d137204ac0cf81a28393143c3a040e181c2185430241c5839213940e242f18156034a124c36d0d7a09241784255881e0952217c30918dd09e609c866904f106f60de842e891335541488132885f10bc24444a79a5e1a62217c27d085d12862f289a8891b0d0c47a443388661214244c1b1037621fa210c50d0e0a1bf4210443384fa10ca242c4ab1189093e1278c8f15550f362ba83cd0b61120e2f288c68903179447b44798bca24aa215cb6901690ad6369842a85570ad4155427386ca09ca169c51305a505de2b9817688970eec25f44418bea17943124433886606f40db88c482430bec0908c97087b0d0c3e4443391be10be0d8890c88572da40b944138766104a20dc8b710fe1bdc45c435986ca0d621d7c3af096d106615087e0882f193c48a44138d421aaa205c52b17a10ffe2a98cc8852711ac14943fb875e1402149c67105250fae68883a302650ece2818647067907064c0897f072625f20aac155076607021efc67505d90bbe21b8118810f100c22087af010d0876350821d05dd0d9e1b3886e86470c0c191405580aa0f7a1f4c217093a0ffa02ac05506060bfc46643df80aa235c180895887bb357c4b443db85160bc2155c04705550f563da833b0f5630ba066c14907a9030606080cc87b3090c01343d78bea196c22543d5828a009a1e4c27507910f4626c8c6687930f241e781b710fd0f3e45083c9836a0efe0df890c874300640068132803f007c089843c809f00ec2c0804e873f1334327869c844b1c7c112400b80161c62066c0cd004d08ae05b85e504550e364ea866513250e06171864519990ab61c682ad03360e7a156c9d3071a0e8449a838111660e7c15689d7122e1cc41368950875708642fd80d702f10e9e277854a874309d41cfc9a3116606cc48b438d93a222cc0da89168717154c2e9432989b60ca21c3c39318790e1646c82d886df0bec3e442e1869e0b82119c35b19a9039e1b780e6845f08bc119833c8707045467a438191da22cc0d6891686b31a8c67c414f829e1532005c14f00150b664d982d919dd0d5e361862e85d71d3c238878884f30d6413c42c58716156c190414f829e0b1211bc52d06ad005628a84030a5208dc00a850701be038c2368026851332ec144414f85d6053a1adc0c3019e009a175c4cb10a50a0e097811d059e067c0a4808d031d053e0a7885b0506142c429428385d60e041c38385102a146c0da87ef05061514430884910a6114c2a587950dae0b6c20e847f016616921abc3a70d7a181c36743258286051c0cf42eb902a06dc41942c590b6053e1ab8325029e0b141cf82eb079e144c08587d10166047c1df8381070e0e141e44325829e18bc1ad8325058a0e7c1c083851092042c0598815083a065c1c6876886b7053c175850f0c5e21221abc14f09721502192c69f029e0bac1ad83a106ae143c192435786b60e7c4078197021602cc0a782c507020e1c1c2865f0de61074192c62f1089053e1cf86c306b6053c42b83ab10cd0b161ad814f058a0eac42b42c5873e0b14284863d10cd0b161cf814f0bba1b0c162883f06ae117422787f30a8a212a162c35b10ae0bac25e8383064a0b121e7c6b5073d0e361c383850d3e) (ReplayFast.packedGroup 6 0x22e435a88b4839b100c6a840bd82020b7430a80bc837b0c4c38b41bb822a04ca0dac65b0491030667683830191022618880890182051c36c4069837a01a20d8c35503a901a60dd8069036a06c2034c069036a0f3a034c1bd04ea01a40ddc1bb090902f605e81cc83db0e4c0f441bb886606d613b806882ff12f40bf4121898e0c7a05ec1e5017904261a081ba81cf14743af40dd86820372071c0e30df1010e1e08042810f14b404340bd86720e02041c259000101a6084808300d206d444140b189b20e9a041c8f700d3020c03481b51229020e08488ad00d302c413f80e7036a01a42f98083021202c405e8d2f024213640f685f104ae31d20f6c3490a2a2bc466a81a10186049c1ec4121821201a469788b7111e17cc07380b1069214bc1568143112e036c36381210be2095c455845318d9048618783490a2a2bc466a81a10186049c013814704ba0322073c0690be602c4041810910fe247c480825308be193c13688f90432039c1e882ac81cf0d1422f850b0a2e039c299811f0f2a1f4438f851504562442041c1e9010606d4058827f00d217cc041845b01620424480864f024207b408f87d10df614543a78c3d072624420f6c64f08b6132407382ad123e171c1418d0909da11ec3bf82db0dba1f1c0f642838f321e5c36e86db03db189c1eb869681cf142c28b80e6824314bc3638c7281cf039c2dc408383d202c413f80690be6042426580b110fe223c69780830be21e840904083916e0d2428a81a1023e335405983450a36065c28584590b8e14cc3c987950f2e09b438f82db0db6221c0f6839f04320d7c278808284530c5c0c641e38c9e26fa084c27d01630424058892c821302c41e782810211050e32782f90285042603481090162267c29785f10d9e12842f983dd191106fe07183b1088506de327847c816306dc47b81b7037e02c20efc14b195106fe0db81e303be0424034852f122a17cc3278281037d078e034890083bf04240db891083bb0a240dd41d586a623e20dfc5f1123e1b3c2f28c8883770d443cd41b1836e02c20cec127004d04260488109083a2434084c1b7012202c60df887e8123087c1978717024e2bc406580b1021202441f2412184ae31b2073c2db0e81023632782f905ed01a6034850b0a1a023407380e5024206ec0d8887c824323040da887481cf06f4471408d971a01a604681bd00d22312046c19d0242023416780e7196102365f685f1011a01a447b89110a5e1b3c48f81d50bca31c2090c1df03ba32c427c84f5033a0dc404680691242241c486812108e60dba0efc06911ed07760ce806903ba12e4141843a83bb06741b88bed00d20f8c31183c90a66075648f8453122106760468069077e21fa08ec6650d350236219827d00d221fc5f680691222115447b812f0df602cc65884f5062a094c04683690e42247c24084210f7e1c9431482df0c4a08a42e081e90bea07540508c910d7a077410b89af031902360348253124209b41b7808d023a09fc48f406980d210ca073c60703c501a603481df036e06d44508371131206dc4d08cb10696039c0cc80d50c0e33fa073c0e703390d2e0db834b133e06d445089a10a3626a41f184530812268a034c43304fa06d445681df062a0d1c097837505160b5c5f082bf03f201a21bacbed03be1c8428d81b5116e225c45584530a9609b43c9808d0f021b020efc375036e06c446f8375083e10d41b881b707c626844c481df134510d61ba81b71355107e0db841d836a22821bac43304fa14bc136808d090e06d413f826d025e1bec5f68b3d068e1b1c2f8825701b62dbc1ba86ae88131b0466c854a83bf04f40ef43db934604f44c443c98f2632644838921024a245a1b8c30b06e10e9e050819281cf14bc073896e86eb0b3c5f684dd002e05620fac36b03ea0f6a13dcc8318be123c5e6411d8a2e117c2db8be681931a842968448811b02340648917036a09f4459408d8192047413f808d04f606d42068433079232c416784f901662cf445b84530792103412b8883115a132c21089b70f7e110213dc27b011b10cc18a808c84f70f242068433059e2cf421982cf016632c427c83c9123e094c229848108421efc4de89b6823b032413d8433036a2fb418a808d115502f626588ac811b047409782cf017a03140cf80cd011a063213dc43317da2442064c0c9033a06dc48b419d9346032606481b7019206d41a68433025e067408e837511410326486834b06de09ec1a98433023a24440df887f069a04bc0ce8283019202cc0cf891509b223dc0468149121e0d0c0c6844d07260bcc1bb87450e961b5c38283a708390f9628a801b01961b9a1a5c0e517da0d2a130c5fb04c109ae135854887c7047409782cf06eb031405e819f019a02342044371825e0b3c1928370845f32c427d812f062a0d1c1b2828b045e2f821b7c36f11f206d413e888686df23e40db8946863f04e43348494852319a444c422784fe1b1a0efc66b024a043c25d4143845a1c4417b401584fa00544d3408982860a4200ac089002a032c113821f0e2e234c1978127025a026c084401585fe022464a8341123a0d541bb874319320a04044801504de254a00ac51513b21bdc4ed8bc70806006c296838b0a0e1c5c00a8040821302c40ef81088627145400a408984fa0a041898088862f004400681588627))) (q (ReplayFast.packedGroup 6 0x51e20b8900828b01a401088b48287049c0a2818e82832f240d38b66827709d408bc0510a26036e00581d70559034e0cc80c783660236034891c80530d040ee400b811a002c3ae80508017002c136802912d2045c44740bd935224b42f2899e805300a4046c26d001500a60058271005202f40638915120e023414d8108818f031c0d988ac818f050c0d98896817b26244d08143121900a606380bd0052088c49040c7817a00a40638223036622ba063c0bd06aa0bfc1a080290c9e12f41bb87470db633c434e865b0b821b242f983110d0502f64d4890d134200a406d864f097a1b244d585f318f6053c37a4029805204ec06380bd0366247a063c0290276002c17f85f3065a034c48a864f097a0dac0f7831105ce30740c18aef01fa305a05ec0db027600a4243800b017a031c28980ef034202cc08f80d3122a0fcc24082a71221034e01481b30275031e0d988f68053036c4d4890d07ba2684014832d097a147c005836b03de0c4417382e9026a196c21487810f8a0b4c1cc81e88053036c00580c70a4e1a84289848701de0684096812703de0c441cb838f005202b415380d28277036c09d88a110fe220c17f835503a21d1c36d814102f6263425c865b094d050609d88a110fe0d5444182ff03a21d0c37f851f0016121c0a0832d065e0dac0f78311072e0b9c1748135099e32fc0d5414181b621fc1aa82ff03a21d1c36d87450e560d0429386a100160dac28981a11a5e22b408f82a919e20a1c32d833d1a0a0c44131413b81b6002c063c487017b0d3c06382e1043a006405e40dd897a1aa206dc00b04da014203ec6cf0455007603488b48017007403e875d127e007403e813b01ba002c3ae890112be094c4b9400b821602cc35a83490eba036c4bd890112e61b1428e866301ae11a425e835d12f21f6c3ee85fb19ae1ca4125849100c6002a09dc0dd00fa1d7400e8969022f06cc48040dd80fa1d7400e888e80fb01f405bc06912a501f603e8069016e247412c88b480fb01f40288349044e036a064c06912ed01460348051033101f603e80b780d2272a03ec069016e01f408b825d116902de06e80690d421a9c00e80b7069203241878977025e09cc09d8be0816f066405b834d025e0b5c1858be117da04ee16781e105e10376034801d01ba25dc45a822f04b9037603480dd00a2045e034890b113e094c4c240dd803a0db41a78199016e04bc145830b057e08da05bc069022e2232044c66305210076044801d016e037411181b3039e248206ec0b70112007443f851f039e22e40bf88ac816f01a4028801c8113022400e88f90366221a044c01d00fa022448f82ff01ba1d1c36d89150c9e12f434e85c705a6243a044c08903660072044c01d00fa21fc0448223117102261b9808919260a12044c3410392225c1b680dd0e8e1b6c1b988ad097a07ac32d8089050901f60348051983222d200ec07d04fe01f405b813b0a2a335457887d10186049c0138141003a25544a788f90c9e050c0a789431296051c26d8240803b02dc1b0807d027614543e8811f19aa02cc64a851d00a2247c48a801d11ed014603e80b7027633540598c95032e05e406b8197016e0d8403e813b02822bc428a87d1024e3354061802700a202cc64a869f0e9a1f643ed87dd0fbe1ccc3948703045a0c7409a800b132e24e41b2830f048e17e20bcc51d0d4e0a5c45688b71106106c1a287d91a5e12f40bc414180d204ec64a80b70a3a22d44ec891d12a60eac49b401d863612f43278207068a1f640a084eb044a00720bcc01d044a050209dc07d016e04ec09f811f02f2253c47c82a5129905e605b807d027604fc08f836102f2244421e891482f305e405b807d0276144c1a480d7038a036c0e383490d4e0a5c24385f30cf6198c13a864f15a62dc20e3c9cd19fa26420e2c17901ae02dc03e813b027e049c08580b30a260d2413a8adf15a602b40e389cd126626fc2f281c4838f0a5c2f984870cc612f43278b71141e2d8c35c878c82f302dc03e813b027e047c456887f054a22aa09dc06900fa02dc28e89c3116a276448e89530bf6115c1b181c704ea0c9a03ec0b70a3a01f45788c95033224b44a382191142243406b81790bea100c1698525070901f614b88a100d2269c4cf89a105a6267417584510491002e16980d70bf6195c06b83630a3a1bdc2fd87dd0fbe05e40f486ed0e521b7438181cb0436117407f824b0c4e06ac03e8d690276002a0ccc069134d02de03480b70a2a0a241a48cd50fa2049c1ad80c903aa276c4908957139e035c14186c501b606644cd428380d224844ab80d7139e276c24381991336051c12084db000e0a0a064ccd50a2a1f44093835b090e075412e830f03e20e5c1c780c8851301a405b89a71356175c64a82848507100c2928507075a236212ec0690d6a24744a989cb04b32654129c0d7033108ae0348021113d02de03480b7045631fc0cd89da845701a44d381cf135502de14b822b04a6096445680b7139d096603482970be2075405b89db124224ec4ab89c713ba042c2f280d705a62cf43a781e907262d4a05bc0690be21ad419389c3123a254c49b85f3012e035c05b8b31167a2daa129c285045701a411589a1139e1ad44e5422b845609d4034834f052e269c4d4899f01de0b4c22b899d0e9e09261ee85f3070d08ae45081d580d2) (q (ReplayFast.packedGroup 6 0x19ac290813d1462119c0c840d38806353464a810b019604fc022851306921ad40038191022a1384119867d010603a46598b69030611d2012c059004a06ac46d4025821601640658513059a0ab46a684b9051a019c64a88eb0cc61474292805908d22314463874d0fb61f7466b872909220e9432a801301aa009412f88ca80cf066c4784021818a247a005c0ed059e04bc4dc80d30042012c11f8b3d001618c467f400b81da01a40698021062a07140258073059e08fc59e812f137213d400b85f10152023403380d70e7a2d0c5a5800b055a01a409789b909f20b2c000866d11ba26da0e2c0d306d2019c0dfc27f01a5008613f8020827703b402c813b1a9d06562d78119073505be0ca816f00b1022604488b2836f0c8c1b3417b87fa05ec0f441ab800e353427080e78a460d941a4871b027e14542018191196a19f40738233060e0b52094c4970251068e00582ac832f065c4bc419f85a22cda034c30b00d106662a98554832f193c4e641918a22100c2f541558b460e5205dc5e902aa02ea0c7cba30c3a2e920c1c2cd1b2905ee0bd83d506760e220bfc2b7066905ee1ea817b07a60eec580417b95f20f1c6194169835e04d613e800e8263247c0878090821b352c04e4091813a147c0cb837311e21d740868979139a17cc09884db137604d404889c4826b193c25e8469081a143c1c985f105d606dc5388c49187a10443bc41318a260c1205ec75d0179043e0d7891e81cf11b409940dd826e1d3408780e6809709b405b804b04da23e2025c13101ba09f413a827f04da04d44a685f10bca221c0d688cb0692042c2898adf0632002c65880ad129e0ab449f84d70be6012c3278c75099a252a09ac887035a232c085813f0016049c156835b09ae090a091c4030a4a048a098c27504da248a091c771056a111a041cad3046601c4009404b8a26002c65884db0142012c15685f3010612b425781f703be12a41f48b270a0d04862b08bdd06b1046e28882cd08061494283812119661b4c26f838f17be046c19e41219a9a004c4da807107ce354c67740fb8a2211d206ec27f04da2552067c93b13ba17944e340c589022442060cabf01f62c2205ec0e500b101a6145800b025e0d341568be1057e052c17681fd03190056034801480b301a402c406780d2019a010c0690041025e0348096815301a4193409f80d2118204ec06913b101d6034846480e701a44ca404d80d223ba025c4db0325008e364813f0d8d0066486800f114206b408b88de801f003c025899c8023135439c400f80d2269c00780730599003e034800f023e05fc46f89a30262269c4d0890d0032267c287813708d212e402680ed0a26043400880bd0be20e44458847f0efe1bcc011834d081e068c062842280470f740118bce801f01a40bf88df134e268400c804d01da003c086801102f602f42f888c312d20f740918b8a80331c5c03489a7003214440bf80cb01ca0302039c06909ee269c1fd82b709aa06446b180d5135604d432d82b31219013603489a70a26073c1668019921a26ac00c89a2809701a44d089a7021a24b400783b9009a267c1ce839300960a044d4404d8772003c1f2404b8c32113c2f285f11875004603489a70a26004406e401986c602743ef83f0802301a44d388a10a260b344d184db11be006404f8010803301a44d0890d0a3e269c0cb817b0e2e25a41ee85f3133e048c5c48a1d00962e02008c069134e228428982cd09b6237c00883a101ca0064034890d134e144c16689a3026e043434f89ab039e02f42f8804d13de01d40ba83fd0422297200cc069134e144c072899f018a2684287834d09b6003c00c8cad059a268c234890d11be04dc25c851f021a065c31a82670fb21e0c4c4874d0852124c05489ab0cb60e94039836d07fa084467b40c580d2269c2008525037d02a60348469134e10a407381210cb626ac4c4852703ea0db416b809597be1af2026c069134e043434f8a2b1356073c2f8401180d2047c48689a311be04dc4d0851f134e22840cb8513081e327c4b483dd0be60c045df8baf145a2e9c00880cb133e012e287825480232b645df8b23041202a2007c069121a269c289800f0022003406289a3019e26740c188a1033e02540b4878912d20134025812d11be0f8409b83dd0be60c045df8b23175e2e9c56c80a99722105405481ff1731060e06289a3121a03b400581ad11bd033e06289a3121a060c450800b11be0f8409b807f031e033c01e899f08a22b520c7c06911be01fc48689a3026e0f844d3878900d2269c026803f19de2b444d08393133d060e0348131077203140068011134e067c3c4812d09c104c60348d4b134d031603489a70a26148c29d8069134e0314098817a818b01a44d389a109aa267426b88df12d20f742f981230306063c034890d134e144c0cc8789018a06b44504199933a013401f804502c62bec1c98ced133d063e5bb8bbf009a00fc5d783d315b1060e03489a709ae237c4d08969024617cc1ee84d5133a144c251849b000e07344cf82eb07262e0461a8c3d007e0f1c57d417f80d20b4c4d340dd80d234344d3409d8f0e268404e88df026e039a04ec0691342269c3c3809d09b6039c4d083630a3a121c09a83db03260c2c17983dd0cc6037209dc0ed0275046621c811882f7144c4dc417980d224da0a7c06913b5) (ReplayFast.packedGroup 6 0x10e13e81bd1211010600a84d5047a00dc610820f162d00de140801b0046056c13e8277002a0c0c180826f008225e402a892512ca010c01b89610a260b344b1823d05860bac0f681e8808709f449e801b04fa25940718403002a1444291897911fa09dc1668007047a32d405f84df0f5e17842f18261052625ac043817308150106137802305fa0c0c140801b04fa01044c1827d04ee008c0ad80150a4a144c3c58d590bba040c270840f07620d342228bdf05ae1b22020c2810082008c17e827d060600540bf827d130e08f413b892901ca01244bf81c1058617940f44041802a0104083878a80830a0402d801509aa010c195828b05e604a4034836d066e09bc0208b6905de05ec2d5807e808300543d1804080b70a04021836d002a09f4199404385e609f402d8043085e33dc25286c90a820052021c0430029016e14582f3002a19d4174804383e20106289840e80370a04011816904ee23dc0208901026a04c413b80430bc2006c0624043826a010413b80230606010c490826f002a149c13b815700460c0c263848702b623e40d887c90432070c3a1874701661c9c36a86db01de1e2413c832d120e24541d081eb193e06d2021c223091a0a62020c01500b6010c3c580b30a26103c243802302b609f413b830509c204d4181804111ee070c07088f880b705a40114043804605a407282770041010613b8015123e23dc49080e50f160d0c28e80210166093413788f88047008c13b8015043e1c5c19880430626006c0c8838b0081010e20180150a4a18bc31b86311366040c223403792f217944b040298412315458587f71879008e00a80bd002a177400a802900b2026c01b8023026900de26b81de804700540ac852700b205e400a802902b201642f9851306120db429386a10622026c14082eb0046080c63083b7072e010c25c805b031a0b9c093832d071e03bc2838103014e01e421b83a500c201b404880770586065c01b80eb163101de2f98c6d00ee051a048c2ff12e101de5ac81a7046d018600a805900520bac2f9830906220a0413b802100ee024403085e5137e193c17f8b4d02de305a030c931058624cc17f822a80b706041928788804700546a5801500b200a4175815906120c4404d828102f61dbc0118181025a0bb406f86b100c2016c6228c6901d62c4202dc6a7050209dc0108091028218745fe805b16ad018600a805905d60c2404d828104ee0184084802080c317cc0308c49188e30ec30f819680c3226c43c8b088053016401480430316005426d80bd0be608441848061023e051c6368c7d042a2c6208fc0610086016400a84db09ae00a40c482810f12084409a8309020606143848109847a0242030c04300b2005426b8029031202f414081350a26068419f82f304ee094c010807701220d441bb87430daa0182048c09113a5018611689350bca2702021cd4b002900a600a805905a6092402c8015008602f4140809b002a008c08f8229026a09dc0308253004201dc01481090e861b54327822d139105be0d3818e80c304d413b85f100c201b60ce8c1480c30bec17f895e8047144c0c681a1040a13a419585250bba16d435e80228087005405e80590492026c0368229050209dc076817b041a080c10385ef04d6064c0c0816f000a0204121824700c20a845cf8ae7181a301c0218bf4832705ec13582770bde05bc002821b051e094c09a807708320bd460b416f82f617bc1048197058605bc0f1807682df0004343819c82b30054289827d05020f0a036c24900b2026c00a819302de04440ac806d04b5094e4cb8479131d092602c87610029067657680eb1811037e03880df033908a61ce84710451091e2bd85811875020600286b300762bd2030c06103b61c1c3868ca31aea020456a8ae315fa1cbc5734243977e2c2c62a8c01008630f2104c209186a06ac57d420981d608220ebc1d7071908de6328c510c862ef2117c307068e0a2c231827f1996080c190406980d2144c00a422b83da301a034c5150a2601a402c801d035a0232113c23d0c4d0896012804c832b01c40ca41238a4a144432a812307ce11d20b3c1330df504060808191002611bc0b3421d80d61dc210dcc3f18ae1fdc586420996061f045854207955a332a0fecbed0015075e33486631331057e018857302be0164371840d03ad07de03a87770dd602120ebccdb03ad027e3b9809e82f3136c6ac40b7962a31ac0d58c5c803f101400f4015826a02dc00a808d035e0dc402640b7811a09f40fe801504ee05e405b82810152003c10381f70385081e13e800f05f601ca05bc26f016d05e613b817883fb039400a41f7835e02cc167805883eb161c05a41ef847a0b0c60941e9987217bc61d41e18772172204fc3b9013d01d61dc807483bb0ee431d41d7877234520e8c3b90751073e22881e88397134c0f441c988ba07a20e3c4c503d107161e581e883570f1c0f4419f878a07a20c1c3bd03d10576316842a809f0f1402740bb8a5202ea034c37100d1055600788a080b7016c0aa87150f6209142d185d50c0104f60ae816d173d04962898789007e32b206ac0d5024a2cec1648b4e824b0b2c0cf40d5966a2d12069c06d0ccd01fe14085d080cf01fc0f4402580ce1864012828d058e042c02c80cb0a261ad46a684b901a60b3415681530cf604943ed8cd7118a)))) (q (q (ReplayFast.packedGroup 6 0x14d41bc804b01260fbc6a981231942110a025c0ed15aa277c07a8ac102362cf2023c139026e241a01fc29f0041009e010851301da036a010c27f01da011c0a2809d06f209d402f804d034600fc01381c90041009e0fe80ed0346002c1a484d9014202c40a18c9100b604b42f880a9019a27c456280af07660cf414a8d62804309d402681fd00be012c11f827f001603b41a4802100b617c40548b5916122cf40be86fa804303b40268275008e09fc005802100aa33545788bdb0186049c013808f00a101562f880a91779008613f80ed009a068c01f827500be0234023800b0352008407f80b319aa01cc2f880a90182305410082c917fd008613a81fd009609fc07681a3007e02740a280470de2326418d814f0192015c03985f101520be460a400b8042002c2f98021012e0154025808d01ae03f45ad405584da01a402a827501da019a034c05501fa03dc01080ed0692056c13680970be60e8c034805b04fe051402b86c680d304ec59440558042002e02a8bed04ea002a02ac02100a9019e1d18d1102ce2cf41f58bda808f09fc1be8144804303b4289802101b60092010c51300ce0b34289802106fa338a010c02102b6054c07e816302ea2e7a010c06702b6042c09f85130d6a03b41a483651a961354186837f0a6a0184145812b058a066435c8cdf057a011c15582350a0e0084136840680c3011409984891aaa045408982e703ca0b8c28382510462177c5ee405f8096035c046405b99aa2f6c38d80c30222355401381490345015e13a804b047e0dec1bc800f00aa33545ed85150e36068c0618127007e009c120852b0d42100c0e684130932025202ac00f003a013604681ad0099007e00f8cb480a3063409785f3012e2b62024c09f03a100fe01f84d90142077a021c2c3002a22da01fc761001e00fc021827f0289010e007801d007e0c3c0a5804b04fe023406b809d0d8e072420583df0bea079c12587270f6e089a020cc25034900fe00780508073001405a403784ae17c4000402390fe00743ae8059115a07540cd88b7027e042c289834701ba22cc166823d000e008413a801d0a260b3456985f1002e095c6738709000a332c2e885ab047100861a38365051609cc11880ab15bd00560e481cf1389001600285cb002a003c0a240158a4a0aec002c00f0b1200542e682110b0e161400283a50042084c02a8707194601841018036804300141d285cd0b0e00541088042800b17342c18587002a0844002803901f600843618023181a15dc08b8b9f00b2058c09e8ae716fa01ac6d940238b9a160c2c38015000e001401c853701f600843618023032a045c02c817502da2bf45c1803f1021008e2c18587002a001401c80fb00421b0c0118b550aee012459c4023800a00e401085cd0b0a160c2c380150422162407d86c30426010402b81750045015e2bb8ad5009305940114041810201540208afc8073352c002c5cb0d9e00142e585870b0609d4054851508e900161b98589002a001410885870b0616142e6854f182a012461d40218b060054010854f0b9a00e41b98211182a161c61d8589000a1614024cc6d054200ec2bf870b0e6e084c1018b0917fe1fdc0a680b9046d00e62e586c88043160c2c385cb002a1b1c07d80390b821b2413a804b019e074c0104039842200542c385830b96173401c809d01f6301c02b89c48073172c00a85890b0e16142e6800f042622dc01c809d021a001c29b8005054200a4585819501e22d6a01cc5cb001e22dc1018213013a17340038211002a16242c385850ada25e43648275009609b4117815d07fe016c29b8005010200e40ed81950aee1c1c0b880491946017c33f8ad480b725e41a382bd116e02746a6805b0582005c129875d004233a406b80d480b7042c04e405783da2732021cc07181a084c021404997ea30043438c028073162400a82110b0e16142e680390e261c3c10980548073084400a85870b9a084c01b8039009100de01b8ae2807300e40308afd18a6015c33f85a30ea2086c15182c700b62ed2030c03900c61cbc2e2808b058e086c55684a515aa1fdc5d5405b894a2ab202ac005010200a42bf8049980e3034021c7f715cd01066958098807300e461b8af5038a30ba01cc039029a1fdc626403995fa060c582403797f21fdc5fd401b835e055200ac5cb0b9a005400d89c5039e003c45b401b8b0e172c00a801b0139008e08b80588037160c07d40158b9a0b0c0e485870b06003c00e80fb1155003e13e800f0046006c00a8916804706bc0114015802a352c01b8281026a043c0114037802a135413b8619006e01041098211007210942f7806d004609dc09a8619035e008201cc01509aa18640208043009209dc00a80cb086233742ed8038809300540fa85790025010e00a85230ef5010600a84d5047a00dc01180411826083c5838043009201542384041802a13540208023058601540d7891080ab005426a8007037901260b58163170e2dd40d584a31709010600a84d5008208f40038023008606f4175404380f605ec2518163177603ac5d64041802a135411e8037000e010457581ef020a2d24083802302b6005402181250f12069c0888ba080830054020853709aa09f4137823d000e083c0ff8b0715ca0b0c024894505d605ec08c82ef15860914589404984fa03941ee85f31629) (q (ReplayFast.packedGroup 5 0x2b6c5d88575005600bc30f8bd917aa012c033843f1676014c042815f00661b8c0328b250e1e01140ed8437052e009a015c215005600b45c98075011a2cec07981f6805b01ec0458bd70ae2085403a81e10d2216745d481fb173500ae2e0802b006200bc0168b2517622e4c5bc8595093a0344157807880eb03f43d486d100ea0852046c57505ca07845db8599087e2f52045cadb0b82022c15885f281172f2c10a8057175205d41128079164a03e400781b703f20bb203ccba917961a445eb8bc1001e082c11a81f915b60ae4176817501fa063411281b680cb2b6c0b58b78805300a43d980b700ca03640cf8b0a80cb2c0c10a8c5480c30074030800f03450106021806f06920e84020403d8b5e0012005c03d007e01e423a80651aa6160c080800a810f039c00540118022002a041c3570015020635a800a80ff0ca4005407d85b2002a009c013001501e63b8800a80ef0b340054073830e002a038c62f001501be09f800a80db03bc005406b8216002a034ccef0015019e29a800a80c3135c005405f89aa002a02dc5250015015e26d800a80ab1b1400540518d86002a027c53f0015013629d800a809714dc00540438a26002a01fc511001500e66a6800a806f022401b40278376141a012cd0d0015008614e800a803f1774005401d9a96002a00ac015008622aa002c0050ba1005e32d83ae8017002c007801c801706fc06380ed00fa000e0108027004a06b401f8021004e0094076801f055a071c09f810b008a1ad413f800b04ea012c1868051007203b4026804f0222000c64f81510ee2005a028c1c9123d013e2708ad6809703b4156827f02a6012c0278139120d013e33d8adb03ae072456a404b84ea03b40228038803f09d4010803f004e04fc085804501da007c01ccd0f10220874051401f804209b413a8523007e009c289813f021603b41a48427003e0de41be80671aa6344403780710106093c01c82ab042d007e1368275009600fc0108027004a144c13f800b084e0de41be8007003e2b54026c16515cd007e2918513027e0d2400a801f04660ed43b8404b8042148c01f813f0216144c13f800304ea3584251804b0caa0052025c0ed027e157408580030a46144c00589e909460d2424f80ad194900fe13a83490042042c09f86b50a26009c01f804b06ca09b4245830d0242343429a8061058a0a2c0cc86770ca2156415e8bdd0555012e01085131a1a00fc01380ed055a00840128047004200fc35a867b004e054c07682ad0016012c56e820104160fe41fa83ef173a2e5413d8bb31786013c5dc404b804200fc35a826d004e054c076813f0216011413f800b0692) (ReplayFast.packedGroup 4 0x6cc0dc88c48027008401a806c801b003c43f800f00c221dc13f801a8017003c0308877001e0064004c1af10fd0016007840300b6110c074800d08d6004c02f80051b2a01c40048c950c620992004c05500a22da2002c05f002605ec2d58403085a05ec05d800480030004019804700590006001867b00c2054c019800100622b6c013803f00b628c40048bcb014a0fdc007800b00d100265e0820b009a00245c94001801e19ec0308153178209fc45b801d1796188430f801f00022f5401582690b2d00c602d867b006600fc01881751751009e0e584e117890076007867b00c2054c5e08027002a00ec01b83f90039009e2e780268077003c33d801f04ea00aa01bc0fd15b500ce0308224804f0184013403186fa013a017c90100c223540d6800f111d00b600782ac805701540398036804f138400e4009804e2edc2cd857500562b6c1fa8bb1007600240bb81e102c210343d387a5164a1c3c68981d900ba08846b98b3a8013009c0158adb07ea2ec45db803b089600042cd85750c3e2f645ea8201173600240168b3b00ba1d6c3158cdb0e1e2f5c0f981dc805b08045cd80630092103420a8b25047635ca015cbb70b8201ec015817b0c32188430f800117aa1764445858d164a03e41e682210bd9009e02b8a3107da0fbc1f38bcb1782))) (q (ReplayFast.packedGroup 3 0x92000c00f00020184004801c800300040aa8083001e001c01988b3000a003c45680dd10fd001e01c805f000e006a002c00f117100060008155001e020c45c400180b6003c01f801f000221ec002807f00ee21bc01680dd11390016006800f003e000444288b710f61bdc3ed86db112200e425c8061036e08f408e40018d4e01840008011000e003c006805b0022100c01c80210746204403e88d91aa62fbc21f800501a50086201803f0cf9007e3538039003e0004008800700b6100c01f8cb5046603a433e401f801a01c435386c8803b003c43b4001801e0224000401b80c2021a006c00d04fe0062006c00d00c2) (q (ReplayFast.packedGroup 2 0x260d98000800f06e40004005835a0006000804300090006007805b00160024000806100b2001c456806f0692008c009802f10fe34bc088811506020d8c29080dd0d52005c4594009801e003445b823d00020054005806100de01ac01180450be634bc0208c6b007a00a2003c00f1172020400540058972) (ReplayFast.packedGroup 1 0x2000c03088c48003000400380188007001400480610066237a000c0030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22477 : (runProg 6 (evenMask 217) (s22477,get4 s22477 0) p22477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6275 := (m.poolC false [10, 53] [60] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s22477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4115 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z6080,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1871,(R Z7609 u104 104),Z1871,Z1871⟩,(R Z2813 u39 39)⟩,⟨⟨(R Z162 u20 20),Z4804,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z6588,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2159,(R Z7841 u64 64),Z2159,Z2159⟩,Z3051⟩,⟨⟨Z380,(R (R (R Z5245 u62 62) u79 79) u126 126),Z380,Z380⟩,⟨(R u60 Z1429 60),Z6850,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2322 109),Z3463⟩,⟨⟨Z595,(R Z5656 u106 106),Z595,Z595⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7254,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2532 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z6244,Z1095,Z1095⟩,⟨Z1948,(R Z7722 u64 64),Z1948,Z1948⟩,Z2852⟩,⟨⟨(R u84 Z187 84),(R (R Z4857 u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1322,Z6664,Z1322,Z1322⟩,Z2223,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z469,(R (R (R Z5312 u62 62) u79 79) u126 126),Z469,Z469⟩,⟨(R u29 Z1473 29),(R Z6900 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2398 45),Z3530⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R (R Z5736 u62 62) u106 106) u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1762 u106 106),Z7347,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2587 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4588,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R Z6400 u64 64),Z1160,Z1160⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7747 u64 64) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u78 Z281 78),(R (R Z4930 u79 79) u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1357,Z6732,Z1357,Z1357⟩,(R u60 Z2248 60),Z3299⟩,⟨⟨Z536,Z5527,Z536,Z536⟩,⟨(R u29 Z1501 29),Z7096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2486 u80 80) u104 104),Z3613⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z5805 u62 62) u126 126),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1822,(R Z7375 u104 104),Z1822,Z1822⟩,Z2628,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4715 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,Z6520,Z1186,Z1186⟩,⟨(R Z2052 u39 39),Z7789,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3004 60)⟩,⟨⟨Z332,(R (R Z5019 u62 62) u126 126),Z332,Z332⟩,⟨Z1402,Z6809,Z1402,Z1402⟩,(R (R Z2292 u106 106) u124 124),Z3351⟩,⟨⟨Z568,Z5599,Z568,Z568⟩,⟨(R u29 Z1568 29),Z7152,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2515 113),Z3649⟩,⟨⟨(R u84 Z923 84),Z5980,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1838,(R Z7531 u104 104),Z1838,Z1838⟩,Z2734,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4212 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z6136,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7692,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2822⟩,⟨⟨(R Z166 u20 20),Z4826,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1255 29),(R Z6604 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z7847 u64 64),Z2197,Z2197⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5259 u79 79),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u84 Z1441 84),(R Z6858 u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2329,Z3489⟩,⟨⟨Z607,(R (R Z5661 u62 62) u126 126),Z607,Z607⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7269 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2552 113),Z3733⟩⟩,⟨⟨⟨Z35,(R (R Z4506 u62 62) u126 126),Z35,Z35⟩,⟨(R Z1118 u24 24),Z6272,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1968,Z7730,Z1968,Z1968⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4872,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z6681,Z1330,Z1330⟩,Z2231,(R Z3233 u64 64)⟩,⟨⟨Z488,Z5443,Z488,Z488⟩,⟨(R u29 Z1483 29),(R Z7013 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3540⟩,⟨⟨(R u16 Z731 16),(R (R Z5748 u62 62) u126 126),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R Z1788 u39 39),Z7351,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2591 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4615 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),Z6424,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7760,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2942⟩,⟨⟨(R u78 Z287 78),Z4970,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1368,(R Z6747 u64 64),Z1368,Z1368⟩,Z2253,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z547,Z5547,Z547,Z547⟩,⟨(R u93 (R u78 Z1529 78) 93),Z7122,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u49 Z2494 49),Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1826,Z7384,Z1826,Z1826⟩,(R Z2651 u20 20),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4734 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1229 88),Z6536,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z2084 45),(R Z7803 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u103 Z345 103),Z5028,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1408,Z6832,Z1408,Z1408⟩,(R u45 Z2299 45),Z3357⟩,⟨⟨Z574,(R (R Z5606 u62 62) u126 126),Z574,Z574⟩,⟨(R u93 Z1583 93),Z7160,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2519 113),Z3671⟩,⟨⟨(R Z957 u20 20),(R Z6000 u104 104),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1847,(R Z7542 u104 104),Z1847,Z1847⟩,Z2772,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4236 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z6168 u64 64),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1927,(R Z7705 u104 104),Z1927,Z1927⟩,(R u103 Z2830 103)⟩,⟨⟨Z176,Z4838,Z176,Z176⟩,⟨(R u93 Z1292 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2210,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5283 u62 62) u79 79) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1447 84),Z6869,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2357 109),Z3498⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5691 u62 62) u106 106) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1712,Z7317,Z1712,Z1712⟩,(R u113 Z2556 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4546 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1124 88),Z6288,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1973 u104 104),Z7734,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u88 Z2875 88)⟩,⟨⟨(R Z244 u77 77),Z4889,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,(R Z6687 u64 64),Z1348,Z1348⟩,Z2236,Z3242⟩,⟨⟨(R u78 Z502 78),(R (R Z5479 u62 62) u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1488 93),Z7028,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u16 Z2453 16),Z3574⟩,⟨⟨(R u16 Z784 16),(R Z5768 u106 106),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u103 Z1798 103),Z7360,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2605 113),Z3821⟩⟩,⟨⟨⟨Z88,(R Z4659 u106 106),Z88,Z88⟩,⟨(R u88 Z1175 88),(R Z6448 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2043,(R Z7771 u104 104),Z2043,Z2043⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R u78 Z293 78),Z4981,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,Z6769,Z1380,Z1380⟩,(R u60 Z2261 60),Z3318⟩,⟨⟨(R Z560 u79 79),(R (R Z5575 u62 62) u126 126),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1554 29),(R Z7127 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5855 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,Z7390,Z1830,Z1830⟩,(R Z2675 u124 124),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z6559,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z7811 u64 64) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3041⟩,⟨⟨(R u16 Z358 16),(R (R Z5052 u62 62) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1412,(R Z6838 u64 64),Z1412,Z1412⟩,(R u45 Z2307 45),Z3392⟩,⟨⟨Z579,(R (R Z5623 u62 62) u126 126),Z579,Z579⟩,⟨(R Z1604 u79 79),Z7170,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u49 Z2524 49),Z3677⟩,⟨⟨(R u84 Z970 84),Z6012,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1854,Z7559,Z1854,Z1854⟩,(R Z2784 u126 126),(R (R Z4044 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4252 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z6208,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z7711 u64 64) u104 104),Z1943,Z1943⟩,Z2840⟩,⟨⟨Z182,Z4848,Z182,Z182⟩,⟨Z1309,Z6648,Z1309,Z1309⟩,Z2218,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z5302 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1456 84),Z6875,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2385 45),Z3505⟩,⟨⟨(R u78 Z714 78),Z5704,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1751,Z7329,Z1751,Z1751⟩,(R u49 Z2576 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1135 88),Z6376,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2016 103),(R Z7742 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u88 Z2884 88)⟩,⟨⟨(R Z268 u14 14),(R (R Z4903 u62 62) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1353,Z6704,Z1353,Z1353⟩,Z2242,Z3260⟩,⟨⟨Z522,(R (R Z5504 u62 62) u126 126),Z522,Z522⟩,⟨(R u93 Z1493 93),(R Z7060 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2482 u104 104),Z3589⟩,⟨⟨(R u16 Z794 16),(R (R Z5781 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1818,(R Z7369 u64 64),Z1818,Z1818⟩,(R u113 Z2615 113),Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4702 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1181 88),Z6508,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2047,(R (R Z7775 u64 64) u104 104),Z2047,Z2047⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z314,Z4992,Z314,Z314⟩,⟨Z1394,Z6776,Z1394,Z1394⟩,Z2277,Z3328⟩,⟨⟨(R Z564 u79 79),Z5587,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1564 29),(R Z7147 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2511 113),Z3642⟩,⟨⟨(R Z906 u20 20),(R (R Z5864 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,(R Z7397 u64 64),Z1834,Z1834⟩,(R u113 Z2708 113),Z3882⟩⟩,⟨⟨⟨Z139,(R Z4772 u79 79),Z139,Z139⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6572 u104 104),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2151,Z7830,Z2151,Z2151⟩,(R Z3047 u124 124)⟩,⟨⟨Z366,(R (R (R Z5233 u62 62) u79 79) u126 126),Z366,Z366⟩,⟨(R u60 Z1417 60),Z6842,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2315 109),Z3417⟩,⟨⟨(R u16 Z584 16),(R (R Z5648 u62 62) u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u88 Z1641 88),Z7186,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2528 49),Z3707⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z6028 u64 64),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1864,(R Z7589 u104 104),Z1864,Z1864⟩,Z2791,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4120,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z6092,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7610 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨Z163,(R (R Z4811 u62 62) u126 126),Z163,Z163⟩,⟨(R u88 Z1247 88),Z6592,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2160,(R Z7842 u64 64),Z2160,Z2160⟩,(R u60 Z3054 60)⟩,⟨⟨(R u88 Z382 88),(R Z5248 u79 79),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u60 Z1432 60),Z6853,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2323 109),Z3465⟩,⟨⟨Z600,Z5657,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7257 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2549 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4462 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z6252,Z1114,Z1114⟩,⟨Z1949,Z7724,Z1949,Z1949⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z189,Z4859,Z189,Z189⟩,⟨Z1323,Z6668,Z1323,Z1323⟩,Z2224,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z475,(R (R Z5429 u62 62) u126 126),Z475,Z475⟩,⟨(R u29 Z1474 29),Z6929,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2409 109),Z3531⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z5741 u62 62) u126 126),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1763 u106 106),Z7348,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2588 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4596 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,Z6408,Z1165,Z1165⟩,⟨(R (R u103 Z2025 103) u104 104),Z7748,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u78 Z282 78),(R Z4932 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1358,Z6742,Z1358,Z1358⟩,(R u60 Z2250 60),Z3300⟩,⟨⟨Z541,(R (R Z5530 u62 62) u126 126),Z541,Z541⟩,⟨(R u29 Z1502 29),Z7102,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2487 u80 80) u104 104),Z3614⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R Z5809 u62 62) u126 126),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1823,(R (R Z7376 u64 64) u104 104),Z1823,Z1823⟩,(R u60 Z2636 60),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z6524,Z1187,Z1187⟩,⟨(R Z2053 u39 39),(R Z7797 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u103 Z333 103),(R Z5022 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1404,(R Z6810 u104 104),Z1404,Z1404⟩,(R (R Z2294 u106 106) u124 124),Z3352⟩,⟨⟨(R u16 Z570 16),(R Z5601 u106 106),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1569 29),Z7155,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2516 113),Z3651⟩,⟨⟨(R u84 Z924 84),Z5988,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1839,(R Z7539 u104 104),Z1839,Z1839⟩,Z2737,(R Z3984 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4220 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6148,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7696 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z167 u20 20),Z4827,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1281 93),(R Z6608 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z7848 u64 64),Z2198,Z2198⟩,(R u60 Z3061 60)⟩,⟨⟨Z406,(R Z5263 u79 79),Z406,Z406⟩,⟨Z1442,(R Z6860 u104 104),Z1442,Z1442⟩,(R u45 Z2330 45),Z3493⟩,⟨⟨Z611,Z5666,Z611,Z611⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7284,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2553 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4520,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),Z6275,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,(R Z7731 u64 64),Z1969,Z1969⟩,Z2868⟩,⟨⟨(R u65 Z226 65),(R (R Z4874 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z6683,Z1341,Z1341⟩,Z2232,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z491 78),(R (R Z5452 u62 62) u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1484 93),Z7016,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2420 109),Z3564⟩,⟨⟨Z750,(R (R Z5752 u62 62) u126 126),Z750,Z750⟩,⟨Z1789,(R Z7354 u104 104),Z1789,Z1789⟩,(R u113 Z2602 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1171 u24 24),Z6428,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2029 103),Z7761,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2946⟩,⟨⟨(R u78 Z288 78),(R (R Z4977 u62 62) u126 126),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1369,Z6753,Z1369,Z1369⟩,(R u60 Z2254 60),(R Z3314 u126 126)⟩,⟨⟨Z548,(R (R Z5549 u62 62) u126 126),Z548,Z548⟩,⟨(R u93 Z1531 93),Z7123,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2497 49),Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1827,Z7386,Z1827,Z1827⟩,(R u84 Z2667 84),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1231 88),(R Z6540 u104 104),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2121 109),(R Z7805 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018⟩,⟨⟨(R Z347 u79 79),(R (R (R Z5040 u62 62) u106 106) u126 126),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1409,Z6833,Z1409,Z1409⟩,(R u45 Z2301 45),Z3359⟩,⟨⟨(R u16 Z576 16),Z5607,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1590 93),Z7164,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2521 113),Z3672⟩,⟨⟨(R Z959 u20 20),Z6004,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1848,(R Z7543 u104 104),Z1848,Z1848⟩,(R Z2781 u126 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4246 u62 62) u79 79) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6184,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1936,(R Z7706 u104 104),Z1936,Z1936⟩,(R u103 Z2832 103)⟩,⟨⟨(R u84 Z177 84),Z4839,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1293 93),Z6632,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2211,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5292 u79 79) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),Z6870,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 (R u78 Z2359 78) 109),Z3500⟩,⟨⟨(R Z616 u80 80),Z5694,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1723,Z7318,Z1723,Z1723⟩,(R u113 Z2557 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4547 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1132 88),(R Z6292 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1974 u104 104),Z7735,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2877⟩,⟨⟨Z247,(R (R Z4892 u62 62) u126 126),Z247,Z247⟩,⟨Z1349,Z6692,Z1349,Z1349⟩,Z2237,Z3245⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5492 u62 62) u106 106) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1489 93),Z7029,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2456 u64 64),Z3575⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u103 Z1808 103),(R Z7361 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2612 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1177 88),Z6496,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2044,(R Z7772 u104 104),Z2044,Z2044⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z296,Z4986,Z296,Z296⟩,⟨Z1383,Z6770,Z1383,Z1383⟩,(R u60 Z2262 60),Z3319⟩,⟨⟨(R Z561 u79 79),(R (R Z5579 u62 62) u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1555 29),Z7132,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5858 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R Z7391 u64 64),Z1831,Z1831⟩,Z2681,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4742,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1237 88),Z6560,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2138,(R (R Z7816 u64 64) u104 104),Z2138,Z2138⟩,Z3043⟩,⟨⟨Z360,(R (R Z5056 u62 62) u126 126),Z360,Z360⟩,⟨Z1413,Z6839,Z1413,Z1413⟩,(R u45 Z2312 45),Z3395⟩,⟨⟨Z580,(R (R (R Z5636 u62 62) u106 106) u126 126),Z580,Z580⟩,⟨Z1606,(R Z7171 u64 64),Z1606,Z1606⟩,(R u49 Z2525 49),Z3689⟩,⟨⟨(R u84 Z972 84),Z6016,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1858,(R Z7560 u64 64),Z1858,Z1858⟩,(R Z2786 u126 126),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4362 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1056 29),Z6212,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1945,Z7713,Z1945,Z1945⟩,Z2841⟩,⟨⟨(R u84 Z184 84),Z4849,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1315,(R Z6652 u64 64),Z1315,Z1315⟩,Z2219,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z452 65),(R Z5303 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1462 u124 124),Z6876,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2386 45),Z3506⟩,⟨⟨(R u78 Z715 78),(R (R Z5707 u62 62) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1759 u106 106),Z7330,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2578 49),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4583 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1137 88),Z6380,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2019 103),(R Z7743 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2893⟩,⟨⟨(R Z269 u14 14),(R Z4925 u79 79),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1354,(R Z6708 u64 64),Z1354,Z1354⟩,Z2243,Z3261⟩,⟨⟨Z525,(R (R Z5508 u62 62) u126 126),Z525,Z525⟩,⟨(R u93 Z1495 93),Z7066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2483 u80 80) u104 104),Z3591⟩,⟨⟨(R u16 Z795 16),(R (R Z5784 u62 62) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1819,(R Z7371 u104 104),Z1819,Z1819⟩,(R u113 Z2616 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4703 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1182 88),Z6512,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2048,Z7776,Z2048,Z2048⟩,Z2999⟩,⟨⟨(R Z322 u39 39),(R (R Z5000 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1395,Z6777,Z1395,Z1395⟩,Z2286,Z3333⟩,⟨⟨Z565,Z5593,Z565,Z565⟩,⟨(R u29 Z1565 29),(R Z7149 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2512 113),Z3644⟩,⟨⟨(R Z907 u20 20),(R (R Z5868 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,(R Z7493 u104 104),Z1835,Z1835⟩,(R u113 Z2713 113),Z3883⟩⟩,⟨⟨⟨Z141,(R Z4773 u79 79),Z141,Z141⟩,⟨(R u88 Z1243 88),Z6576,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2156,(R Z7831 u64 64),Z2156,Z2156⟩,(R Z3048 u124 124)⟩,⟨⟨(R u16 Z368 16),(R Z5235 u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u60 Z1420 60),Z6845,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2316 109),Z3422⟩,⟨⟨Z585,(R (R Z5652 u62 62) u126 126),Z585,Z585⟩,⟨(R u88 Z1647 88),(R Z7207 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2529 49),Z3708⟩,⟨⟨(R u84 Z1017 84),Z6052,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1866 u104 104),(R Z7597 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2796,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4198 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1023 84),Z6096,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1905 109),Z7625,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z164 u20 20),Z4815,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1251 88),Z6596,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2162,Z7844,Z2162,Z2162⟩,(R u60 Z3055 60)⟩,⟨⟨(R u88 Z385 88),(R Z5249 u79 79),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1434 u20 20),(R Z6856 u104 104),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2325 109),Z3471⟩,⟨⟨Z601,Z5658,Z601,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7259,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2550 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4463 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1116 u24 24),Z6260,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1950,Z7725,Z1950,Z1950⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z194,Z4864,Z194,Z194⟩,⟨Z1324,(R Z6672 u64 64),Z1324,Z1324⟩,Z2225,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z480 u14 14),Z5432,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 Z1475 29),Z6930,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3533⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5743,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1765,Z7349,Z1765,Z1765⟩,(R u49 Z2589 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4599,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z6412,Z1167,Z1167⟩,⟨(R (R u103 Z2026 103) u104 104),Z7754,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z284 78),(R (R (R Z4935 u62 62) u79 79) u126 126),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1359,Z6743,Z1359,Z1359⟩,Z2251,Z3310⟩,⟨⟨Z542,Z5533,Z542,Z542⟩,⟨(R u29 Z1505 29),Z7105,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2490 49),Z3615⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R Z5812 u62 62) u126 126),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1824,Z7381,Z1824,Z1824⟩,(R u60 Z2642 60),Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4730 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z6528,Z1190,Z1190⟩,⟨(R Z2055 u39 39),(R Z7798 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u103 Z336 103),Z5025,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1406,Z6812,Z1406,Z1406⟩,(R u45 Z2297 45),Z3353⟩,⟨⟨(R u16 Z571 16),Z5602,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1580 93),Z7158,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2517 113),Z3654⟩,⟨⟨Z934,Z5992,Z934,Z934⟩,⟨Z1844,(R Z7540 u104 104),Z1844,Z1844⟩,Z2750,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4227 u79 79) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z6156,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1924,(R Z7697 u104 104),Z1924,Z1924⟩,(R u103 Z2827 103)⟩,⟨⟨Z172,Z4833,Z172,Z172⟩,⟨(R u93 Z1286 93),(R Z6620 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z7852 u64 64),Z2199,Z2199⟩,(R u60 Z3062 60)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5266 u62 62) u79 79) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1444 84),(R Z6861 u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2331 45),Z3495⟩,⟨⟨(R Z612 u80 80),(R (R Z5670 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7285,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2554 113),Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4527 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1121 u24 24),Z6283,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1971 u104 104),(R Z7732 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2871⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4887 u62 62) u106 106) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,Z6684,Z1342,Z1342⟩,Z2234,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z496 78),(R (R Z5462 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1485 93),Z7019,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3566⟩,⟨⟨(R u16 Z782 16),Z5757,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1791 u39 39),Z7356,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2603 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),Z6440,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2041,(R Z7769 u104 104),Z2041,Z2041⟩,(R u60 Z2960 60)⟩,⟨⟨(R u78 Z290 78),Z4979,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1370,Z6757,Z1370,Z1370⟩,(R u60 Z2256 60),(R Z3315 u124 124)⟩,⟨⟨Z558,(R (R Z5557 u62 62) u126 126),Z558,Z558⟩,⟨(R u93 (R u78 Z1532 78) 93),Z7125,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u49 Z2505 49),Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R Z7387 u64 64),Z1828,Z1828⟩,(R u84 Z2670 84),Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z6544,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u109 Z2122 109),(R Z7809 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3037⟩,⟨⟨Z353,(R (R Z5045 u62 62) u126 126),Z353,Z353⟩,⟨Z1410,Z6834,Z1410,Z1410⟩,(R u45 Z2302 45),Z3373⟩,⟨⟨(R u16 Z577 16),Z5612,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1592 93),Z7165,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2522,Z3674⟩,⟨⟨(R Z960 u20 20),Z6008,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1852,(R Z7544 u104 104),Z1852,Z1852⟩,(R Z2782 u126 126),(R (R Z4042 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4247 u62 62) u79 79) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1035 84),Z6192,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1937,(R Z7707 u104 104),Z1937,Z1937⟩,(R u103 Z2833 103)⟩,⟨⟨Z180,Z4844,Z180,Z180⟩,⟨Z1304,Z6636,Z1304,Z1304⟩,Z2212,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5296 u62 62) u79 79) u106 106) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1451,Z6871,Z1451,Z1451⟩,(R u109 (R u78 Z2364 78) 109),Z3501⟩,⟨⟨(R Z617 u80 80),(R (R Z5700 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1735,(R Z7319 u64 64),Z1735,Z1735⟩,(R u113 Z2558 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4548 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),Z6360,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1976 u104 104),Z7738,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u88 Z2879 88)⟩,⟨⟨Z251,(R (R Z4896 u62 62) u126 126),Z251,Z251⟩,⟨Z1350,Z6696,Z1350,Z1350⟩,Z2238,Z3246⟩,⟨⟨Z512,(R (R Z5497 u62 62) u126 126),Z512,Z512⟩,⟨(R u93 Z1490 93),Z7055,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2467,Z3579⟩,⟨⟨(R u16 Z786 16),(R Z5773 u106 106),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u103 Z1809 103),(R Z7362 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2613 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4671 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1179 88),Z6500,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2045,(R Z7773 u104 104),Z2045,Z2045⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z300,(R (R Z4989 u62 62) u126 126),Z300,Z300⟩,⟨Z1390,(R Z6771 u104 104),Z1390,Z1390⟩,Z2273,Z3320⟩,⟨⟨Z562,(R (R Z5582 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1556 29),(R Z7137 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2509 113),Z3639⟩,⟨⟨Z883,Z5859,Z883,Z883⟩,⟨Z1832,Z7393,Z1832,Z1832⟩,(R u49 Z2682 49),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4744 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6564,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2145,Z7824,Z2145,Z2145⟩,Z3044⟩,⟨⟨(R u16 Z362 16),(R Z5209 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1414,(R Z6840 u104 104),Z1414,Z1414⟩,(R u109 Z2313 109),Z3405⟩,⟨⟨(R u16 Z582 16),Z5643,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u16 Z1618 16),Z7182,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u49 Z2526 49),Z3691⟩,⟨⟨Z979,Z6020,Z979,Z979⟩,⟨Z1859,(R Z7580 u104 104),Z1859,Z1859⟩,Z2787,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4363 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z6223,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z7715,Z1946,Z1946⟩,Z2843⟩,⟨⟨Z185,(R Z4852 u106 106),Z185,Z185⟩,⟨Z1318,Z6656,Z1318,Z1318⟩,Z2220,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5305 u62 62) u79 79) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1469 29),(R Z6877 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2394 45),Z3527⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z5715 u62 62) u126 126),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1760 u106 106),(R Z7331 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2579 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4586,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,Z6392,Z1146,Z1146⟩,⟨(R u103 Z2021 103),(R Z7745 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2916⟩,⟨⟨(R u78 Z275 78),(R Z4926 u79 79),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1355,(R Z6712 u64 64),Z1355,Z1355⟩,(R u60 Z2245 60),Z3263⟩,⟨⟨Z531,Z5510,Z531,Z531⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z7087 u104 104),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R Z2484 u80 80),Z3593⟩,⟨⟨(R u16 Z796 16),(R (R Z5788 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1820,(R Z7372 u104 104),Z1820,Z1820⟩,(R u113 Z2617 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4704 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1183 88),Z6515,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2049,Z7784,Z2049,Z2049⟩,(R u60 Z3000 60)⟩,⟨⟨(R Z323 u39 39),Z5007,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1396,(R Z6778 u64 64),Z1396,Z1396⟩,(R (R Z2289 u106 106) u124 124),Z3335⟩,⟨⟨(R u16 Z566 16),Z5594,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1566 29),(R Z7150 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2513 113),Z3645⟩,⟨⟨(R u84 Z920 84),(R (R Z5871 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1836,(R Z7514 u104 104),Z1836,Z1836⟩,(R u113 Z2720 113),Z3884⟩⟩,⟨⟨⟨Z154,(R (R Z4777 u79 79) u106 106),Z154,Z154⟩,⟨(R u88 (R u84 Z1244 84) 88),Z6580,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2157,Z7834,Z2157,Z2157⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 Z371 16),(R Z5236 u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 Z1423 60),(R Z6848 u104 104),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2319 109),Z3427⟩,⟨⟨Z593,Z5653,Z593,Z593⟩,⟨(R u88 Z1650 88),(R Z7240 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2530 49),Z3710⟩,⟨⟨(R u84 Z1018 84),Z6060,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1867 u104 104),(R Z7606 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2808 u39 39),(R (R Z4113 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4200 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1024 84),Z6128,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1906 109),(R Z7689 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z165 u20 20),(R (R Z4824 u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1254,(R Z6600 u64 64),Z1254,Z1254⟩,⟨Z2189,Z7846,Z2189,Z2189⟩,(R u60 Z3056 60)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5256 u62 62) u79 79) u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1440,(R Z6857 u104 104),Z1440,Z1440⟩,(R u109 (R Z2328 u77 77) 109),Z3488⟩,⟨⟨Z606,Z5659,Z606,Z606⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7266 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2551 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4474,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z6268,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1957,(R Z7726 u64 64),Z1957,Z1957⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z4866 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z6680,Z1327,Z1327⟩,Z2229,Z3211⟩,⟨⟨(R u78 Z486 78),(R (R Z5441 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1477 29),(R Z6951 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2411 109),Z3536⟩,⟨⟨(R u16 Z729 16),(R (R Z5745 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1787 u39 39),Z7350,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2590 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4614 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1169 u24 24),Z6416,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7759,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z286,(R (R Z4964 u62 62) u126 126),Z286,Z286⟩,⟨Z1360,Z6746,Z1360,Z1360⟩,(R u60 Z2252 60),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z546,(R (R Z5540 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1527 93),Z7121,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2493 49),Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5816 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1825,Z7383,Z1825,Z1825⟩,(R u60 Z2645 60),Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4731 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,(R Z6532 u64 64),Z1200,Z1200⟩,⟨Z2083,(R Z7800 u104 104),Z2083,Z2083⟩,(R u60 Z3007 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z5027 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1407,(R Z6831 u104 104),Z1407,Z1407⟩,(R u45 Z2298 45),Z3355⟩,⟨⟨Z573,Z5603,Z573,Z573⟩,⟨(R u93 Z1581 93),Z7159,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2518 113),Z3660⟩,⟨⟨Z936,Z5996,Z936,Z936⟩,⟨Z1846,(R Z7541 u104 104),Z1846,Z1846⟩,Z2763,(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4231 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6160,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1925,(R Z7704 u64 64),Z1925,Z1925⟩,(R u103 Z2829 103)⟩,⟨⟨(R u84 Z175 84),(R (R Z4836 u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1287 93),(R Z6624 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2209,(R u60 Z3066 60)⟩,⟨⟨Z429,(R (R (R Z5275 u62 62) u79 79) u126 126),Z429,Z429⟩,⟨Z1445,(R (R Z6862 u64 64) u104 104),Z1445,Z1445⟩,(R u45 Z2334 45),Z3496⟩,⟨⟨(R Z613 u80 80),(R (R Z5678 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7312 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2555 113),Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1122 88),Z6284,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1972 u104 104),(R Z7733 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z232 65),(R Z4888 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R Z6685 u64 64),Z1347,Z1347⟩,Z2235,Z3237⟩,⟨⟨(R u78 Z497 78),(R (R Z5471 u62 62) u126 126),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1486 93),Z7024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2435,Z3572⟩,⟨⟨(R u16 Z783 16),(R (R Z5759 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u103 Z1796 103),Z7359,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2604 113),Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4651 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),Z6444,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2042,(R Z7770 u104 104),Z2042,Z2042⟩,(R u60 Z2962 60)⟩,⟨⟨(R u78 Z291 78),Z4980,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1374,Z6766,Z1374,Z1374⟩,(R u60 Z2258 60),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z559 u79 79),(R (R (R Z5570 u62 62) u106 106) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z7126,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5852 u62 62) u106 106) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,Z7389,Z1829,Z1829⟩,(R u84 Z2673 84),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4740,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z6548,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R u109 Z2128 109),(R Z7810 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3038⟩,⟨⟨Z354,(R (R Z5049 u62 62) u126 126),Z354,Z354⟩,⟨Z1411,Z6836,Z1411,Z1411⟩,(R u45 Z2303 45),Z3385⟩,⟨⟨(R u16 Z578 16),(R (R Z5615 u62 62) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1594 93),(R Z7166 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2523 49),Z3675⟩,⟨⟨(R u84 Z967 84),Z6011,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1853,(R (R Z7545 u64 64) u104 104),Z1853,Z1853⟩,Z2783,(R (R Z4043 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4248 u62 62) u79 79) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),Z6200,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1940,(R Z7709 u104 104),Z1940,Z1940⟩,Z2835⟩,⟨⟨(R u84 Z181 84),(R (R Z4847 u62 62) u126 126),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1307,Z6644,Z1307,Z1307⟩,Z2217,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5301 u62 62) u79 79) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1453 84),(R Z6873 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2383 45),Z3503⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5703 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,Z7323,Z1736,Z1736⟩,Z2575,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4563 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R Z6372 u104 104),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2015 103),(R Z7741 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u88 Z2881 88)⟩,⟨⟨Z263,(R (R Z4899 u62 62) u126 126),Z263,Z263⟩,⟨Z1351,(R Z6700 u64 64),Z1351,Z1351⟩,Z2241,Z3255⟩,⟨⟨Z519,(R (R Z5501 u62 62) u126 126),Z519,Z519⟩,⟨(R u93 Z1492 93),Z7057,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2473,Z3585⟩,⟨⟨(R u16 Z787 16),(R (R Z5777 u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1815,Z7368,Z1815,Z1815⟩,(R u113 Z2614 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4687 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1180 88),(R Z6504 u104 104),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2046,(R Z7774 u104 104),Z2046,Z2046⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z308,Z4991,Z308,Z308⟩,⟨Z1393,Z6772,Z1393,Z1393⟩,Z2275,Z3325⟩,⟨⟨(R Z563 u79 79),(R (R Z5586 u62 62) u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1557 29),(R Z7146 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2510 113),Z3641⟩,⟨⟨(R Z904 u20 20),(R (R Z5862 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1833,Z7395,Z1833,Z1833⟩,Z2705,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4749 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z6568 u64 64),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2150,Z7825,Z2150,Z2150⟩,(R Z3046 u124 124)⟩,⟨⟨(R u16 Z364 16),(R (R (R Z5220 u62 62) u79 79) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1416,Z6841,Z1416,Z1416⟩,(R u109 Z2314 109),Z3413⟩,⟨⟨(R u16 Z583 16),(R (R Z5645 u62 62) u126 126),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7185,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2527 49),Z3696⟩,⟨⟨Z988,Z6024,Z988,Z988⟩,⟨Z1860,(R Z7587 u64 64),Z1860,Z1860⟩,Z2789,(R Z4056 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4414 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,Z6228,Z1091,Z1091⟩,⟨Z1947,Z7716,Z1947,Z1947⟩,Z2846⟩,⟨⟨(R u84 Z186 84),Z4854,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1321,Z6660,Z1321,Z1321⟩,Z2222,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z459,(R (R (R Z5308 u62 62) u79 79) u126 126),Z459,Z459⟩,⟨(R u29 Z1470 29),(R Z6882 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2395 45),Z3528⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z5723 u62 62) u126 126),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1761,(R Z7345 u104 104),Z1761,Z1761⟩,(R u49 Z2586 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4587,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z6396,Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R Z7746 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z277,(R Z4928 u79 79),Z277,Z277⟩,⟨Z1356,Z6726,Z1356,Z1356⟩,Z2246,Z3298⟩,⟨⟨Z533,(R (R Z5519 u62 62) u126 126),Z533,Z533⟩,⟨Z1500,(R Z7094 u64 64),Z1500,Z1500⟩,(R (R Z2485 u80 80) u104 104),Z3596⟩,⟨⟨(R u16 Z797 16),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1821,(R Z7374 u104 104),Z1821,Z1821⟩,Z2626,Z3831⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4714 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1184 88),Z6516,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2050,(R Z7786 u64 64),Z2050,Z2050⟩,(R u60 Z3003 60)⟩,⟨⟨(R u103 Z330 103),(R (R Z5010 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1401,(R Z6798 u104 104),Z1401,Z1401⟩,(R Z2290 u106 106),Z3339⟩,⟨⟨Z567,(R (R Z5596 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1567 29),(R (R Z7151 u64 64) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2514 113),Z3647⟩,⟨⟨(R u84 Z922 84),Z5968,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1837,(R Z7523 u104 104),Z1837,Z1837⟩,(R u113 Z2726 113),Z3885⟩⟩,⟨⟨⟨Z159,(R (R (R Z4782 u62 62) u79 79) u126 126),Z159,Z159⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6584,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2158,Z7835,Z2158,Z2158⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z376 u24 24),(R Z5242 u79 79),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u60 Z1426 60),Z6849,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2320 109),Z3460⟩,⟨⟨Z594,Z5654,Z594,Z594⟩,⟨(R Z1655 u80 80),Z7241,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2531 49),Z3712⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6068,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1868,(R Z7607 u104 104),Z1868,Z1868⟩,(R Z2810 u39 39),(R (R Z4114 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22477 ok22477)
