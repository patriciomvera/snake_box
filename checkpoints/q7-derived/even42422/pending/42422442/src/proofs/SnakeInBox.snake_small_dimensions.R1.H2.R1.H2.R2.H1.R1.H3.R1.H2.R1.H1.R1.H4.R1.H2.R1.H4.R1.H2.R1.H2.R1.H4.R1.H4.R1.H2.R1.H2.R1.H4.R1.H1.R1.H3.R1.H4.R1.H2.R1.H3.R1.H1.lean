import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s36765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277175) (lf 882802289357127728) (lf 57349)) (node (lf 792726454291169416) (lf 9371909846634584522782) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874249) (lf 1130493675953225742) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501005) (lf 8707655911099364409352) (lf 8389501005) (lf 8389501005))) (node (node (lf 110512261111941) (lf 783718705078321192) (lf 9076861042636729712710) (lf 110512261111941)) (node (lf 4362477615) (lf 810742496564248620) (lf 4362477615) (lf 4362477615)) (node (lf 64327135158341) (lf 1130534358420930582) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 8707836057283482812428) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 963880277192015907) (lf 98966046916740) (lf 98966046916740)) (node (lf 450601) (lf 8265060178308352278580) (lf 450601) (lf 450601)) (node (lf 1663131) (lf 891820483057057819) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 1153018271562596372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552453) (lf 138550545711156) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588483047582) (lf 1130484879457419272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 7305703376888051138596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3506559) (lf 8707836077074692112432) (lf 872488965)) (node (lf 24741897609229) (lf 7527055300772736909352) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 1130533258372415502) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298226494919463764140) (lf 1062924286098538504) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 878297596391964716) (lf 140753863868496) (lf 13758472325)) (node (lf 1466419) (lf 9371846803936382615596) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1062939682415673380) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 8781388847497343172622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819742003734659206) (lf 105563719991326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 918834385179476022) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1130538759554515012) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 9076861015148939018260) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952419553314) (lf 139650862661696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 137997836746760) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140754334629998) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 7969885242734605287460) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 9002902928456405270596) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 8264961092519480180776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 1130512368053829652) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 6051198665889813790732) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745353871) (lf 900827139535339566) (lf 1153056760375722092) (lf 11745353871)) (node (lf 103915996881045) (lf 9297978763947629002798) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130522264866586662) (lf 1777753) (lf 1777753)) (node (lf 135256306680024) (lf 972855590743834638) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1261056275651919880) (lf 117659019165736) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389140541) (lf 7896125303430559924288) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1107994370387132486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 9076590800270807924758) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 138552827412566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 698136016963354636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 8707908128071660404772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 1153049061109858372) (lf 10134560903)) (node (lf 131404458762415) (lf 9371864816135868874792) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783528134) (lf 747682760361295894) (lf 130856783528134) (lf 130856783528134)) (node (lf 2007157) (lf 7305703363693911605260) (lf 2007157) (lf 2007157))) (node (node (lf 1450125) (lf 1008906383028650038) (lf 1450125) (lf 1450125)) (node (lf 65424633159703) (lf 7527091336166825705524) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 96767425773616) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 6493992585651732906004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15033958558) (lf 100067235512366) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 9372081008709192351820) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 17181139024) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 140747555340310) (lf 3309861) (lf 3309861))) (node (node (lf 7046766629) (lf 7379508364282998194206) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 137998105182220) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241449) (lf 7969732104954111623176) (lf 15638241449) (lf 15638241449)) (node (lf 3178857) (lf 882796791798988838) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1153029268558086192) (lf 1106053)) (node (lf 1044931881915957384) (lf 6641602578033813061672) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 110514274869385) (lf 1130500273023090702) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 7969876220142187741192) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 900812289282998307) (lf 1062968266563715152) (lf 1006739467)) (node (lf 4362477609) (lf 9371756731943835041836) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 747687708499165220) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 6051198666989325418510) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691241495) (lf 112163272949836) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 9298122882434240004148) (lf 532521) (lf 532521)) (node (lf 6510321741) (lf 138001863278660) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002337) (lf 8560172037099036901396) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125905424130181) (lf 112162400469046) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559295) (lf 1130493675550572552) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 1071986464089030764) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 8707655926492527198244) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 13087522846) (lf 8781695110963702595632) (lf 1409392645)) (node (lf 59926672416781) (lf 6715425583125804515368) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 140754333843470) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 8707836055084459556872) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 864785697394393132) (lf 9076861052532334362712) (lf 1171471)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 1130537657895387172) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896681) (lf 7231916388498450808846) (lf 16577896681) (lf 16577896681))) (node (node (lf 963870386419851398) (lf 117658348077086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564827) (lf 963870381587464246) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 138001997496390) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 7305649325995941199894) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 1044920334828765192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 5460866824533992112136) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 1153030367264423972) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 13423108168) (lf 1044942872669454404) (lf 1105927)) (node (lf 8707709976289488437388) (lf 7527136365566029725736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1130522263658627092) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479568) (lf 6124994649384040972300) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11745222795) (lf 1144009973803499566) (lf 11745222795) (lf 11745222795)) (node (lf 846776247694688404) (lf 9298023799943902789678) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973401673) (lf 1130533259983028262) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 8560262105793049591822) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 9298122889031309770816) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 140754334302278) (lf 17248821471) (lf 17248821471)) (node (lf 3293455) (lf 7969876227838769135638) (lf 3293455) (lf 3293455))) (node (node (lf 22542605918217) (lf 139654889193596) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 1130485979237498892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 1153049058962374692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 1153052359644790852) (lf 11208351879)) (node (lf 131403384938639) (lf 9298122875837170237480) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 882790749182656534) (lf 130856783495310) (lf 130856783495310)) (node (lf 13724936101522781798452) (lf 882782498147827724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1543675923) (lf 918839888039215168) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 7379562419573154644020) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1044931880975925296) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 7969732111551181389844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 11677630510) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 1144052852273938516) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1062968269717995608) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1153049058022850582) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128457) (lf 7084369466302363254814) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453641) (lf 1130531059214909452) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 6494001586253917896712) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 972874282441506864) (lf 1204359)) (node (lf 11745468587) (lf 774711500521963560) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1130512367651176462) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590605) (lf 9076680864566774104072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 918841537642201128) (lf 140751984590928) (lf 7453250302387237781643)) (node (lf 106114751783081) (lf 7379562415175108132908) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726248130400518164) (lf 882795697320525860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783959) (lf 7969669057857863204878) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447049751) (lf 138546787287107) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 7379562420672666271798) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 1044942876092203076) (lf 8389369933) (lf 8389369933)) (node (lf 17249050849) (lf 8560181044298291658772) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412526040113757855906) (lf 138550679928886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 1130500272620437512) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1108015258624950299) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 9076861030542101807152) (lf 4630683653)) (node (lf 97318390292645) (lf 810740297540993064) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1130493676355878932) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 9076842994153359736840) (lf 17114718383) (lf 17114718383))) (node (node (lf 1215997189164187654) (lf 918841537910636588) (lf 8781713156148537688168) (lf 1215997189164187654)) (node (lf 1482805) (lf 9298167914032467279916) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1130500274633703462) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 7305793436785970806798) (lf 16577798361) (lf 16577798361))) (node (node (lf 5972877333) (lf 94569274638376) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 9371909859828724056118) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 8781388851895389683734) (lf 3383707) (lf 3383707))) (node (node (lf 127005875314855) (lf 123158993305676) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 1071941932593037320) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 1152998479547695112) (lf 7986864231) (lf 7986864231)) (node (lf 3211601) (lf 1071946878650286116) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 13690830915) (lf 140750642348100) (lf 4764803079)) (node (lf 61026184060943) (lf 7896107275837910876200) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 1130533258775068692) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1990771) (lf 7305649320498383061004) (lf 1990771) (lf 1990771))) (node (node (lf 9597722761) (lf 963877534721294388) (lf 9597722761) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 918829987132964910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 1130537658029604902) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 1153051256509267982) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 109962706092076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 1135017065582329928) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 138004279394384) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 1153029266813255702) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128487) (lf 7895963155152276619294) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023060679) (lf 1130494775330652172) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 675614716265152520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473761) (lf 7305703377987562766374) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 819744752982736926) (lf 1062958370958999622) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 6641611587432091074604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 85222218137622) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 1153029266142167052) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 963875879145463872) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 9298023803242437673012) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827027) (lf 1071953478740197424) (lf 1827027) (lf 1827027)) (node (lf 14093884496544365527102) (lf 7231871355800711905300) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 139649654702126) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 16844980251) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130537661385048152) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 7231871364596804927524) (lf 3375405) (lf 3375405))) (node (node (lf 128104447402149) (lf 9297978755151535980574) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 1130534357749841932) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 7969741112153366380552) (lf 16040943819) (lf 16040943819)) (node (lf 3482023) (lf 140748629082150) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1098975073886928944) (lf 1335443)) (node (lf 15772016811) (lf 9371720700947792756776) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 1130522263255973902) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1135037413930598604) (lf 8560181037701221892104) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887797121270128132100) (lf 1008898686447255592) (lf 140753058463824) (lf 9887797121270128132100)) (node (lf 11879686313) (lf 9298023798844391161900) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254295) (lf 972867689868099620) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 7305649321597894688782) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 9298023804341949300790) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1071964473856475204) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 140747421122580) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 12885590080) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 891787497707888648) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 140754334613612) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 8707745998485074772004) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 13087653934) (lf 891820483728162884) (lf 11074084997)) (node (lf 130304007577765) (lf 7084369471799921393704) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1130500273425743892) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976881) (lf 1153051256106614792) (lf 7449976881) (lf 7449976881))) (node (node (lf 11745222795) (lf 819750800632234030) (lf 9076870070726705397868) (lf 11745222795)) (node (lf 7852171301) (lf 7379517380278345973806) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061571222) (lf 1130512369261789222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248887001) (lf 8707745986390446866446) (lf 17248887001) (lf 17248887001))) (node (node (lf 172041) (lf 105564391079976) (lf 172041) (lf 172041)) (node (lf 9224227824150015983770) (lf 7527172407557188288576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1071965573368102982) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 6715398561535624495238) (lf 15033172052) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 1107970729612066824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 6493920521460625080328) (lf 7986798631) (lf 7986798631)) (node (lf 3408215) (lf 8560262117887677497380) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 9076770969544670511172) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 918826688598081576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 1130538756333289492) (lf 13624729743) (lf 13624729743)) (node (lf 16443662547) (lf 9076536751577721241612) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879440521) (lf 864791194952532022) (lf 11879440521) (lf 11879440521)) (node (lf 3691307031) (lf 9298122879135705120814) (lf 3691307031) (lf 3691307031)) (node (lf 15101272265) (lf 882802294390292528) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 7969669061156398088212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 1135019264605585484) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 138004682096720) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 1153030366324899862) (lf 3178789) (lf 3178789))) (node (node (lf 3288670245) (lf 774706002963824670) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1130511268005314572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 1153003977105915912) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162467) (lf 8707655927592038826022) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11342520455) (lf 1008895937332641822) (lf 8560262136579375169606) (lf 11342520455)) (node (lf 26941189365801) (lf 6715425585324827770924) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309215443) (lf 1130531059885998102) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 1044912086343876620) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966046916740) (lf 1144019869408149568) (lf 98966046916740) (lf 98966046916740)) (node (lf 3691421737) (lf 9298059832039456702516) (lf 3691421737) (lf 3691421737)) (node (lf 1728715) (lf 1107982275759226928) (lf 1728715) (lf 1728715)) (node (lf 141304358756543) (lf 7969786154746709934100) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274378863047984037892) (lf 112162266251316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 1130480481410842632) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1062977065811017832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 8560036937906308562980) (lf 3457327) (lf 3457327))) (node (node (lf 97318121808009) (lf 7896107270340352737310) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166948361) (lf 1130484879860072462) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501035) (lf 7231916385199915925512) (lf 8389501035) (lf 8389501035)) (node (lf 3342709) (lf 9076861025044543668262) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 90119) (lf 3342711) (lf 7969876242132420296752) (lf 90119)) (node (lf 1044931881915957412) (lf 9298167906335885885470) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57730333745161) (lf 747682759824424974) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389500973) (lf 9002803816279254106120) (lf 8389500973) (lf 8389500973))) (node (node (lf 13490266249) (lf 810740302842593320) (lf 1153051260267364422) (lf 13490266249)) (node (lf 35737416605737) (lf 7896017206044386557996) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327403610181) (lf 1130537656955863062) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260727) (lf 1153040261258608652) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12080816260) (lf 963880284506996808) (lf 12080816260) (lf 12080816260)) (node (lf 4362510377) (lf 9298077846437966217268) (lf 4362510377) (lf 4362510377)) (node (lf 9224371956932425629850) (lf 891820488761327684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 7305793440084505690132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 698140414741495816) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 792723699739787300) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 9002983982254581809200) (lf 1409359877)) (node (lf 59926403964965) (lf 7895990182247599030312) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874296242312) (lf 1071941932995690510) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1135037413527748780) (lf 1107960283043332104) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13758734477) (lf 810742501865848876) (lf 8707908156658962727000) (lf 13758734477)) (node (lf 3691421747) (lf 918828887621337132) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 1130533259848810532) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 9076536752677232869390) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963857191810515078) (lf 109961766567966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 7896125297933001785398) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 140750642962500) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 6125057705276382412822) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 112163608428616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 972852292208517128) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1130538762775740532) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 8560181053094384680996) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 9076689904751377694788) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 9297978760649094119464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 85222083919892) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726385) (lf 7231790286609372577804) (lf 7315726385) (lf 7315726385))) (node (node (lf 1302671) (lf 918829992434565166) (lf 1302671) (lf 1302671)) (node (lf 134702859460773) (lf 7527136368864564609070) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 1044926383417786406) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999036632) (lf 1044913185855504398) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8265060184905422045248) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 1130538759688732742) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 139652339056726) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 698139315498287116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 8781695104366632828964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 131403519221903) (lf 1008898681950863400) (lf 131403519221903) (lf 131403519221903)) (node (lf 122059348295822) (lf 1130494776001740822) (lf 122059348295822) (lf 122059348295822)) (node (lf 68727329415253) (lf 792710505600253964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1450121) (lf 1008913531129298998) (lf 1450121) (lf 1450121)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 138000521101360) (lf 778323) (lf 778323)) (node (lf 141304224653501) (lf 7231862348601457147924) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 303139) (lf 105564793733166) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1135024762163740756) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 17181925456) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 8560262110191096102934) (lf 3326245) (lf 3326245))) (node (node (lf 57727112224777) (lf 7896017198347805163550) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 972862741059141644) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638012073) (lf 8560027915313891016712) (lf 15638012073) (lf 15638012073)) (node (lf 3211625) (lf 7969876236634862157862) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 891809488611885104) (lf 1204357)) (node (lf 1044931881915941000) (lf 6715389554328785485864) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668906183) (lf 882790748645785614) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639757) (lf 8560172030501967134728) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 900812295390167080) (lf 1071975465952673872) (lf 9597722763)) (node (lf 97318524526761) (lf 7084369473998944649260) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762089264516544363790356) (lf 1130494776941264932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 7231790287708884205582) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838725143) (lf 1135019267223158860) (lf 5838725143) (lf 5838725143)) (node (lf 1405158271735988264) (lf 9298167918430513791028) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 8389402717) (lf 972885277557686299) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002305) (lf 9076680871163843870740) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413499013) (lf 12214501430) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559293) (lf 747682759421771784) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 8781442902787499622436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 11275624488) (lf 1153049059767681072) (lf 2483134469)) (node (lf 59926403915789) (lf 7084360464600666636328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 698140415546802196) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 9076770936559321677832) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603750411) (lf 900814494413422636) (lf 1153051261475323992) (lf 25840603750411)) (node (lf 12282388627) (lf 1008900880974118956) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1130538757407031332) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896665) (lf 792711605111881742) (lf 16577896665) (lf 16577896665))) (node (node (lf 7896026205551422750854) (lf 123155906297886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 1144014369366638646) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 972886377069330459) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 738672807629848598) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 139651399532616) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115941660810297348) (lf 1130531058946473992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 630578719991365640) (lf 7986815079) (lf 7986815079)) (node (lf 3375437) (lf 972867685371740196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 13422362691) (lf 1062957271447371844) (lf 1006706695)) (node (lf 1433647) (lf 8265006128515753967656) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1044920335634071572) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657385143260479536) (lf 6125057699778824273932) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 96217938911367) (lf 819754099167117364) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 9371810776238875213870) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287332425) (lf 1071947981182058534) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 8707836058382994440206) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 9371909865326282195008) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 118757658394704) (lf 15101305049) (lf 15101305049)) (node (lf 3424537) (lf 8560172038198548529174) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 6715371534432717832222) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430052551) (lf 738675560435449868) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 6493929528659879837704) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 9076861023945032040484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 1153055658179723332) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 9298167911833444024360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 1130511268676403222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13724936101522781667380) (lf 7969876222341210996748) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10134659219) (lf 105564055699520) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 7527136372163099492404) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 1130531061630828592) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 8560027921910960783380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 117659421818926) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 9298167937122211463254) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1130533263338471512) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 9076861016248450646038) (lf 3260711) (lf 3260711))) (node (node (lf 7046766601) (lf 7379517371482252951582) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745223) (lf 1062934733606715404) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 7231871349203642138632) (lf 16040960235) (lf 16040960235)) (node (lf 3375473) (lf 972868784883367974) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1044931877553176624) (lf 1335431)) (node (lf 11611234443) (lf 7895981175048344272936) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 85221681266702) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590573) (lf 1153029265873731592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 107213658685480) (lf 1062977062656868432) (lf 1155085)) (node (lf 11879702697) (lf 7527136367765052981292) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 6125057700878335901710) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985488019) (lf 1135024762163740739) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 7527136373262611120182) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130531062973005892) (lf 15101305037) (lf 15101305037)) (node (lf 17249050817) (lf 972858889278717972) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412490009117514285188) (lf 139650191573046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 882780298318929928) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1108015261108060268) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 882795692287361060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 1153051258790969392) (lf 4630814725)) (node (lf 130304007577771) (lf 8264952085320225423400) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 747682760227078164) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 1153049057083326472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1215997190170861578) (lf 94568939421740) (lf 9076861061328427384936) (lf 1215997190170861578)) (node (lf 3557187621) (lf 9372080991117006307372) (lf 3557187621) (lf 3557187621)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 882783597659455502) (lf 17248985321) (lf 17248985321))) (node (node (lf 188425) (lf 95668786282536) (lf 188425) (lf 188425)) (node (lf 1400987) (lf 9298167919530025418806) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 1130531063107223622) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 1153011674626949142) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 138552156323916) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649893058) (lf 1130534357481406472) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 7231763262812585050120) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 1098968476817162276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543626759) (lf 1335380) (lf 8560262135479863541828) (lf 1543626759)) (node (lf 25841409253391) (lf 8265042157312772997160) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1071941933398343700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 738667310071709708) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171597) (lf 1008913530995081268) (lf 1171597) (lf 1171597)) (node (lf 1098981675319459988) (lf 7896125293534955274286) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709622509769) (lf 1130538757541249062) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 1153052356020912142) (lf 2056427) (lf 2056427))) (node (node (lf 10671546511) (lf 112161729380396) (lf 10671546511) (lf 10671546511)) (node (lf 16980091053) (lf 1144024264971288648) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 129752774836304) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 891795194960723990) (lf 3473695) (lf 3473695))) (node (node (lf 2751782921) (lf 8264898036627138740254) (lf 2751782921) (lf 2751782921)) (node (lf 15503909063) (lf 792718755963994124) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 7969669054559328321544) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 792724799251415078) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 864780749256523806) (lf 1098987168514834502) (lf 1122313)) (node (lf 8781505959783715618958) (lf 7379481350381815316524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 137998776270870) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 7969885229540465754124) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 1008911880586788928) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 7527172400960118521908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 1130534360165761072) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 747678907372978196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 24741763391493) (lf 100067638165556) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114341567) (lf 138003205521435) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1130538760896692312) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789))) (node (node (lf 97318121824393) (lf 7527136360068471586846) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 1098963530625744908) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787)) (node (lf 3195253) (lf 8560262118987189125158) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1107982273275887664) (lf 1597587)) (node (lf 15771984011) (lf 6641611585233067819048) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 1044920335231418382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135037413930598572) (lf 1153030365385375752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11610988683) (lf 1134999476013858856) (lf 1071986461069115472) (lf 11610988683)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 1130522264732368932) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 738668409583337486) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 7527172402059630149686) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1130534361507938372) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 8707836061681529323540) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 891797947497889800) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1099009161364930670) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 9076680879959936892964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 12080930868) (lf 7969885260326791331908) (lf 13221568645)) (node (lf 130304812916909) (lf 7379517376979811090472) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468997) (lf 882790749048438804) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449944145) (lf 1153055654153191432) (lf 7449944145) (lf 7449944145))) (node (node (lf 1171595) (lf 878301994572759086) (lf 1153052362329145452) (lf 1171595)) (node (lf 7852171285) (lf 7527091332868290822190) (lf 7852171285) (lf 7852171285)) (node (lf 9076770979996205891734) (lf 91269867634726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153056760913527000) (lf 1153029266276384782) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5972860937) (lf 109962437656616) (lf 5972860937) (lf 5972860937)) (node (lf 1548349) (lf 900825484228100160) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1130534361642156102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 747680006884605974) (lf 3195149) (lf 3195149))) (node (node (lf 8486322024707362447522) (lf 16912449620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026932878448541828) (lf 1130538755527983112) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3424599) (lf 8707836070477622345764) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 1153040265016705092) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 7896125290236420390952) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845511) (lf 140754333892628) (lf 16040845511) (lf 16040845511)) (node (lf 16577880275) (lf 1153011673955860492) (lf 16577880275) (lf 16577880275))) (node (node (lf 1450127) (lf 900819991971561526) (lf 1450127) (lf 1450127)) (node (lf 7986405415) (lf 9372080992216517935150) (lf 7986405415) (lf 7986405415)) (node (lf 123159866687688) (lf 1130511270421233712) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 8707538824106122330132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1581215) (lf 138550008840236) (lf 1581215) (lf 1581215)) (node (lf 4362592303) (lf 1144026463994544204) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 134150821412944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 972859988790345750) (lf 3195173) (lf 3195173))) (node (node (lf 26940786647049) (lf 8264916051025648255006) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 891797947766325260) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 6125057697579801018376) (lf 15638257865) (lf 15638257865)) (node (lf 3195235) (lf 9076590809066900946982) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13490004103) (lf 774711497837576227) (lf 8707836089169320017990) (lf 13490004103)) (node (lf 35737416622125) (lf 7084360466799689891884) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1062934734277804054) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1062926485121794060) (lf 16443547829) (lf 16443547829))) (node (node (lf 10000416900) (lf 1144019866924638272) (lf 10000416900) (lf 10000416900)) (node (lf 450613) (lf 9371846808334429126708) (lf 450613) (lf 450613)) (node (lf 2056403) (lf 1130538758212337712) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 8707655917696434176020) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414891845003001860) (lf 12080283700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 698136016694919176) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 8781397866791225835556) (lf 3277113) (lf 3277113))) (node (node (lf 128104984289445) (lf 918821191039942686) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 698140415144149006) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 792708306576998408) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162487) (lf 1153051258119880742) (lf 3162487) (lf 3162487)))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 8560172052492199690288) (lf 548871)) (node (lf 8560081976655523119240) (lf 9371954882630858309662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125765) (lf 1130494775464869902) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315497005) (lf 7305793433487435923464) (lf 7315497005) (lf 7315497005))) (node (node (lf 900812293645844612) (lf 819747502097350696) (lf 1153055658313941062) (lf 900812293645844612)) (node (lf 3288703017) (lf 8264952087519248678956) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 1130538756467507222) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 1135006070466052148) (lf 532533) (lf 532533)) (node (lf 1810525) (lf 1130512371275055172) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 882786896194338836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517145063557) (lf 105565330604086) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702576) (lf 1130485978969063432) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 140753058881640) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 7969786163542802956324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 1153040263674527792) (lf 2483101701)) (node (lf 26941055082509) (lf 8264925063722461151272) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 1130534357884059662) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 140746615816200) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 810742495423397932) (lf 1153049062452035672) (lf 112711552835717)) (node (lf 12282405043) (lf 7896125292435443646508) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1071946881670430756) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372058511608756486326) (lf 1153011674090078222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386419851410) (lf 112160789856286) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 9298077847537477845046) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 140754334285892) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 6493992586751244533782) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120682653817520134) (lf 13422461000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 972862740790706184) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 140754334679156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260743) (lf 8707755005684329529380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 1153030369411907652) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 9371765736944066543656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 137998642053140) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315529777) (lf 666609716033650700) (lf 7315529777) (lf 7315529777))) (node (node (lf 1433743) (lf 918841538044854318) (lf 1433743) (lf 1433743)) (node (lf 134702859460757) (lf 7896071250339426730030) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401685) (lf 1130531060959739942) (lf 5973401685) (lf 5973401685)) (node (lf 140753864818904) (lf 1062927584633421838) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 253979) (lf 138549740404776) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 9298077853035035983936) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098192) (lf 140750777180230) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736542807803314182) (lf 1130484879725854732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 8707529810309797806088) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 9003056033251550101540) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 9076861041537218084932) (lf 13355786375)) (node (lf 131403384971431) (lf 1134999473396285480) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855441318030) (lf 792718756635082774) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727329169461) (lf 7969786150348663422988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96766553849992) (lf 1144014371850010678) (lf 96766553849992) (lf 96766553849992)) (node (lf 135801968418967) (lf 9297978767246163886132) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 972874286937866288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 7305649324896429572116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 109962840309806) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 1144031961552699476) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1044953871208480856) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8707836062781040951318) (lf 3162407) (lf 3162407))) (node (node (lf 3288670217) (lf 8264952079822667284510) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852103) (lf 1130522263121756172) (lf 48933703852103) (lf 48933703852103)) (node (lf 1049465172316979368) (lf 8707601867903835865096) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309929) (lf 8707745999584586399782) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 7969885249331675054128) (lf 1335429)) (node (lf 1400875) (lf 7379472340983537303592) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1130511268139532302) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639725) (lf 8707745983091911983112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 900827139132686376) (lf 1098997064119550032) (lf 11476770955)) (node (lf 106114751783085) (lf 7379517379178834346028) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 792723704772952100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 666610815545278478) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 117653516222531) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9371954894725486215220) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 972885282054144068) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 1153029266679037972) (lf 17249067233) (lf 17249067233))) (node (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559281) (lf 1130494775062216712) (lf 17248559281) (lf 17248559281)) (node (lf 7852564517) (lf 1099008061853302892) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 9002803831672416895012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 11274838056) (lf 8781713125362212110384) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 7379508369780556333096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 1130485979774369812) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 1153040260990173192) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448981879698046982) (lf 900827139401121836) (lf 1153052360986968152) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 1135001672419541036) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 140754334023716) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001705) (lf 7969786151448175050766) (lf 17249001705) (lf 17249001705))) (node (node (lf 1543675913) (lf 138549069316126) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 972886381565771846) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 7969732112650693017622) (lf 3482023) (lf 3482023))) (node (node (lf 127005338443943) (lf 13690896460) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 1062934733338279944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 7969624018563054534664) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 1044925280483409956) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543577607) (lf 13423370312) (lf 1098986069003206724) (lf 1543577607)) (node (lf 26941189316623) (lf 7527172394363048755240) (lf 26941189316623) (lf 26941189316623)) (node (lf 990904631520952460) (lf 1130531059751780372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657385143260282928) (lf 6493992581253686394892) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 11745222791) (lf 864790095440904244) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574676) (lf 7527172397661583638574) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 1130534359494672422) (lf 6510288981) (lf 6510288981)) (node (lf 2072827) (lf 1153040261392826382) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 918844280784126024) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 138003205521488) (lf 17248821469) (lf 17248821469)) (node (lf 3359007) (lf 8707745990788493377558) (lf 3359007) (lf 3359007))) (node (node (lf 3288670247) (lf 7379454321087469649950) (lf 3288670247) (lf 3288670247)) (node (lf 15503794375) (lf 1130493675819008012) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 7231799291609604079624) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 1153051257985663012) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 756694358199435294) (lf 972886377069412422) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 9371954888128416448552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 891797948437413910) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 8560172032700990390284) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 105558753960000) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 864790090139303988) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 1062946279485440048) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 9076536755975767752724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 123156980039726) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 9372081019704308629600) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1071975468972752984) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1153051257046138902) (lf 3309863) (lf 3309863))) (node (node (lf 97318121824421) (lf 7527091324072197799966) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964745) (lf 1130533258238197772) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 7305658325498614562824) (lf 15906726091) (lf 15906726091)) (node (lf 3408241) (lf 1062940778772955174) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1062946276331094064) (lf 1597575)) (node (lf 15772000427) (lf 8264916056523206393896) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 137998239399950) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 891787498379329544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1206988890263601156) (lf 963862690173468712) (lf 1071984262045827152) (lf 1206988890263601156)) (node (lf 12953460911) (lf 864785692092792876) (lf 12953460911) (lf 12953460911)) (node (lf 65426915254343) (lf 891802896575283236) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 6493992582353198022670) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 1144052852273938499) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 7896071254737473241142) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 1062957274601717828) (lf 16980386013) (lf 16980386013)) (node (lf 17248821441) (lf 1044916484390387732) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412526037914533249156) (lf 109964048269376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 882790748243132424) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1108015258960576620) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 7969876235535350530084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9003083061446384140336) (lf 9463472261)) (node (lf 103915728511141) (lf 9297969753449839362088) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 1130494775867523092) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 9003074032256896827400) (lf 7449976937) (lf 7449976937))) (node (node (lf 1215997190170861574) (lf 1144008874291871788) (lf 1153051262549065832) (lf 1215997190170861574)) (node (lf 7852171315) (lf 7896017207143898185774) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002144061571270) (lf 1130511269750145062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 7969876223440722624526) (lf 17248985305) (lf 17248985305))) (node (node (lf 5972877321) (lf 98967321215016) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 9371954895824997842998) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 1062958374113345606) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 139651667968076) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 1098963530357309448) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 7969633025762309292040) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 1107975676206120996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 688195) (lf 8707836088069808390212) (lf 2617368583)) (node (lf 34637770711055) (lf 9298059825442386935848) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 1130534358286712852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679219) (lf 7969732107153134878732) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879440525) (lf 1135006073083625524) (lf 11879440525) (lf 11879440525)) (node (lf 1499191) (lf 963865983540953134) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 140748629696550) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 7231799298206673846292) (lf 2072701) (lf 2072701))) (node (node (lf 12819095703) (lf 11543412780) (lf 12819095703) (lf 12819095703)) (node (lf 1135012671898681516) (lf 9298122893429356281928) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942181) (lf 138004547862608) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 7969885235038023893014) (lf 3490079) (lf 3490079))) (node (node (lf 7046766631) (lf 9297915704756752678942) (lf 7046766631) (lf 7046766631)) (node (lf 14430036103) (lf 1130500272888872972) (lf 14430036103) (lf 14430036103)) (node (lf 7047258153) (lf 8559964864919107715080) (lf 7047258153) (lf 7047258153)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899282953) (lf 963859941058854942) (lf 1107994367903793222) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 8264925065921484406828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060552) (lf 1130522263792844822) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 8707754992490189996044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 900818887158333492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1098975076504469552) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 7231916391796985692180) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88253503491431971867082756) (lf 105565196386356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 129752774959212) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 140751984877656) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 747687703466000420) (lf 3457325) (lf 3457325))) (node (node (lf 128104984289447) (lf 7896071241543333707806) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 1130537656284774412) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 8707610875103090622472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277173) (lf 1153040263003439142) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 140749300170800) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 6715398561528040243240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1130531059349127182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1067481769849749676) (lf 972852292208951304) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472331) (lf 1144006675268616232) (lf 1108015258624950352) (lf 13758472331)) (node (lf 12953460905) (lf 900814489111822380) (lf 12953460905) (lf 12953460905)) (node (lf 103366625961301253300994070) (lf 1044925283906158628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 7969732108252646506510) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 7896107283534492270646) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1098986071620747332) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 1153040261795479572) (lf 3195139) (lf 3195139))) (node (node (lf 30239321546759) (lf 123158187999296) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663171) (lf 1130512367248523272) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130537662861443182) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 1153029267752779812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 130303739076749) (lf 7527091329569755938856) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130511268542185492) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944113) (lf 6051171644292049518604) (lf 7449944113) (lf 7449944113))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 9076897092324469669996) (lf 11745222791)) (node (lf 64324987297813) (lf 7896026214343152943150) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 137999850012710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753999134952) (lf 891790796914212878) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 729109) (lf 112161460944936) (lf 729109) (lf 729109)) (node (lf 4362575925) (lf 7896107289032050409536) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 1098987171132375110) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 1153012774138593302) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 17046683732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 140747891343368) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 9076770951952484466724) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 97318524477583) (lf 8265060171711282511912) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 738675561106538518) (lf 14966907023) (lf 14966907023)) (node (lf 16309182643) (lf 7969741114352389636108) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155209) (lf 900827140072210486) (lf 1155209) (lf 1155209)) (node (lf 7986405399) (lf 7084369478396991160372) (lf 7986405399) (lf 7986405399)) (node (lf 778333) (lf 891809493645049904) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 1153003977911222292) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843359) (lf 139649520484396) (lf 1843359) (lf 1843359)) (node (lf 4362592287) (lf 9298122895628379537484) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 138005084799056) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1044917583902015510) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128485) (lf 9297933719155262193694) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453701) (lf 1130512367516958732) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257833) (lf 6493992579054663139336) (lf 15638257833) (lf 15638257833)) (node (lf 3260771) (lf 1153018272770555942) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11342520453) (lf 774711505823563816) (lf 1153040265150922822) (lf 11342520453)) (node (lf 3288719405) (lf 7379508371979579588652) (lf 3288719405) (lf 3288719405)) (node (lf 16309182611) (lf 1130533258909286422) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 140746884251660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12080816274) (lf 918844288233209928) (lf 12080816274) (lf 12080816274)) (node (lf 4362526761) (lf 918833285667848244) (lf 4362526761) (lf 4362526761)) (node (lf 1728667) (lf 140749300785200) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 8781442893991406600212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044026257412) (lf 117659824472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1130481580922486792) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1071984265065775208) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 1153012775078117412) (lf 3359035) (lf 3359035))) (node (node (lf 128104447385737) (lf 7896125284738862252062) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 1130485979371716622) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478765) (lf 7969786148149640167432) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211639) (lf 1153052357631524902) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8707746005082144538672) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 6420241649148895789096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 792718756098211854) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429645) (lf 882780299124572168) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1138699) (lf 864783498371137576) (lf 1044953867785797712) (lf 1138699)) (node (lf 4362477613) (lf 9297969755648862617644) (lf 4362477613) (lf 4362477613)) (node (lf 64327403610133) (lf 140754333909014) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 1153051256375050252) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080563219) (lf 112155823800355) (lf 2080563219) (lf 2080563219)) (node (lf 434217) (lf 8265105214304626065460) (lf 434217) (lf 434217)) (node (lf 6510321749) (lf 107762542051396) (lf 6510321749) (lf 6510321749)) (node (lf 17249067261) (lf 7969876226739257507860) (lf 17249067261) (lf 17249067261))) (node (node (lf 125906229469349) (lf 109963377180726) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 738675560167014408) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 8707908134668730171440) (lf 4630585349)) (node (lf 59926672416805) (lf 9297942731852075089960) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 1130538755930636302) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 8560262102494514708488) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 819749701120606252) (lf 8781713147352444665944) (lf 918828891447050372)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1130534359360454692) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001717) (lf 1153012773601722382) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870385950048390) (lf 10603888670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 9371864823832450269238) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 108862053679174) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1130522262853320712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 140754334695542) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 9002902910864219226148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 13422362659) (lf 972885277557784644) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 7379562412976084877352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 972862741596012564) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047094321) (lf 6051207673089068548108) (lf 7047094321) (lf 7047094321))) (node (node (lf 96217938911371) (lf 95668451049518) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1062940781927301158) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 140747018469390) (lf 2056315) (lf 2056315))) (node (node (lf 1302683) (lf 139649252048936) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 9371864829330008408128) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 140750776918086) (lf 15101321433) (lf 15101321433)) (node (lf 3260687) (lf 882787995705966614) (lf 3260687) (lf 3260687))) (node (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 698140415009931276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1153002877594271752) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 9076843009546522525732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134610055) (lf 17046986878) (lf 1153051260133146692) (lf 10134610055)) (node (lf 105015105872015) (lf 8265105207707556298792) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 1130500273559961622) (lf 130856783528078) (lf 130856783528078)) (node (lf 13724936101522781798484) (lf 1153018271025725452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 900825489529700416) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9371765743541136310324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 1130522265537675312) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 738671708118220820) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351843) (lf 112161863598126) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 1135030259721961556) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130531064315183192) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1153040261929697302) (lf 3211559) (lf 3211559))) (node (node (lf 7046832169) (lf 9297969747952281223198) (lf 7046832169) (lf 7046832169)) (node (lf 57729796874311) (lf 1044920335097200652) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1153011673687425032) (lf 1925227) (lf 1925227)) (node (lf 3342697) (lf 1153029267886997542) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8707755012281399296048) (lf 1597573)) (node (lf 3154485291) (lf 7527046293573482151976) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 891797947900542990) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 8781532959386884407304) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 918826688060915747) (lf 1108004263508508752) (lf 11476787339)) (node (lf 11879702701) (lf 8264961094718503436332) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 1130500274499485732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 6051207674188580175886) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650327059) (lf 117660831105108) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 9372080995515052818484) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 1130522266879852612) (lf 8389369941) (lf 8389369941)) (node (lf 17249067201) (lf 891794095449096212) (lf 17249067201) (lf 17249067201))) (node (node (lf 125906229436549) (lf 123157516910646) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 792718755695558664) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 1153018272636338212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 9003074054247129382960) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 7527082322370501181480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 738675560972320788) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 8707908112678497615880) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215988393071165446) (lf 918828892922937388) (lf 1153055659521900632) (lf 1215988393071165446)) (node (lf 16308920467) (lf 1144008871808499756) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 792724804284579878) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001689) (lf 1153018271159943182) (lf 17249001689) (lf 17249001689))) (node (node (lf 188437) (lf 139648580960286) (lf 188437) (lf 188437)) (node (lf 1466523) (lf 9298122883533751631926) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1130522267014070342) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 117661435084876) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 1130533257969762312) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 8559919828922833928200) (lf 7047274535) (lf 7047274535)) (node (lf 3178833) (lf 1062939679261327396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 13691543628) (lf 1107993268392165444) (lf 2617319431)) (node (lf 61026184060967) (lf 900812290088566824) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062962225558880396) (lf 1062934734143586324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657384043480219696) (lf 7231862344203410636812) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11745353871) (lf 963869282075574307) (lf 11745353871) (lf 11745353871)) (node (lf 1098977826827436180) (lf 900815588623450158) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 1098969578946330662) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 9076861011850404134926) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 105564659515436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 9298077857433082495048) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 127553751547984) (lf 17248821465) (lf 17248821465)) (node (lf 3408159) (lf 8781532967083465801750) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663433) (lf 7527028273677414498334) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 747682759690207244) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 7305586267904576503816) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 7231916401692590342182) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 810737553727979550) (lf 1044943972181082182) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 9372080988917983051816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448841) (lf 1130512368188047382) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101521842143284) (lf 8707745985290935238668) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161191059) (lf 963875884313002048) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 8265006135112823734324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 1130533260654116912) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902398014) (lf 1153011674492731412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 138550143057966) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 96767426125872) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130534362850115672) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 6494001601647080685604) (lf 3326247) (lf 3326247))) (node (node (lf 92919941079177) (lf 8264961087021922041886) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1071941932861472780) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 747672310303211528) (lf 15906726059) (lf 15906726059)) (node (lf 3457393) (lf 1071947978161913894) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1071953475720052784) (lf 1204363)) (node (lf 11745452171) (lf 9297933724652820332584) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 972862741193359374) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 7969885227341442498568) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1207006482449645572) (lf 963877533915988008) (lf 1108013059601662032) (lf 1207006482449645572)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7231862345302922264590) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 92369580261406) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 8265006136212335362102) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1130533261996294212) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 1107966880113098772) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412526040113556504708) (lf 112163071557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1130511267736879112) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130538762238869612) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 8560172045895129923620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 11677491246) (lf 1153052358302613552) (lf 10000343173)) (node (lf 97318390243469) (lf 9371756729744811786280) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 792718756500865044) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 9076861008551869251592) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671480971) (lf 810743601377476654) (lf 1153052362060709992) (lf 10671480971)) (node (lf 3557072917) (lf 9297969756748374245422) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 891803996086911014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 8560172033800502018062) (lf 16443580633) (lf 16443580633))) (node (node (lf 729111) (lf 100066832859176) (lf 729111) (lf 729111)) (node (lf 2056347) (lf 9372080996614564446262) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 1130533262130511942) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 7231871356900223533078) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298439) (lf 14362001492) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 1130537656016338952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 5534689829625983565832) (lf 7986798663) (lf 7986798663)) (node (lf 3359063) (lf 140748494864420) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764852231) (lf 1597524) (lf 9002983993249698086980) (lf 4764852231)) (node (lf 61026049777679) (lf 9371846801737359360040) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1130537656821645332) (lf 16040681671) (lf 16040681671)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171593) (lf 1144013272338382900) (lf 1171593) (lf 1171593)) (node (lf 3691405335) (lf 1135002771931168814) (lf 3691405335) (lf 3691405335)) (node (lf 14564384969) (lf 140754334040102) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 675621313334919188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966579351) (lf 117659287601196) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 963882476215369804) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 130852286480464) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 8560181045397803286550) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 7379472335485979164702) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 882790748511567884) (lf 15503777927) (lf 15503777927)) (node (lf 7047028777) (lf 8707538817509052563464) (lf 7047028777) (lf 7047028777)) (node (lf 3539297) (lf 8560081975002093977638) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205152082650513412) (lf 963877533244899358) (lf 140750776565830) (lf 9740205152082650513412)) (node (lf 1450033) (lf 9297942734051098345516) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 972854491232206860) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704687637) (lf 1135012667535679552) (lf 5704687637) (lf 5704687637)) (node (lf 4362526773) (lf 7896107282434980642868) (lf 4362526773) (lf 4362526773)) (node (lf 1826971) (lf 1130537658700693552) (lf 1826971) (lf 1826971)) (node (lf 141304358887615) (lf 792714903646765076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044227608610) (lf 109963242962996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292319) (lf 698134917183275016) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 140754334449752) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 7969741127546529169444) (lf 3359023) (lf 3359023))) (node (node (lf 128104447402121) (lf 8265006123018195828766) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 140754333827084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613)) (node (lf 3309941) (lf 1153049059096592422) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 8560262124484747264048) (lf 1089541)) (node (lf 1417261) (lf 7379481348182792060968) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1062934733740933134) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930401964) (lf 1044909887320621064) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11610988677) (lf 783720904101576748) (lf 140753326932048) (lf 11610988677)) (node (lf 864788446912544936) (lf 8265042159511796252716) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 103367511432038939215151126) (lf 1130531060825522212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 8560027918612425900046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 9371846809433940754486) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130537660042870852) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 1153049057888632852) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 138551351017536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 85221278613512) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1130538762373087342) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 891802891542118436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 8707755023276515573828) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 7896026211044618059816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 891797948303196180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449747505) (lf 5534689831825006821388) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171591) (lf 900815593925050414) (lf 1153055660864077932) (lf 1171591)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 972868789379727398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999134936) (lf 7969885230639977381902) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 729097) (lf 11274977320) (lf 729097) (lf 729097)) (node (lf 4362575917) (lf 918839882737614912) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1130537660177088582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 7969786155846221561878) (lf 3293453) (lf 3293453))) (node (node (lf 8486322021408760414342) (lf 123159664394326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687899719) (lf 140754333794312) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 666607517010395144) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 1153040262869221412) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9076843027138708570180) (lf 9597689991)) (node (lf 131403519221927) (lf 9298077839840896450600) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 1130493676490096662) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 1153012773467504652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879424137) (lf 963877534855512118) (lf 11879424137) (lf 11879424137)) (node (lf 65424633258007) (lf 7379517383576880857140) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 1130512369932877872) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 6125057704176870785044) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1843393) (lf 98967723868206) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 9298167931624653324364) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 138005219033168) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1062931982679932950) (lf 3260709) (lf 3260709))) (node (node (lf 2751766537) (lf 8264925058224903012382) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 85221547048972) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 738665111048454152) (lf 15638241481) (lf 15638241481)) (node (lf 3342691) (lf 7305793449980110340134) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13490004101) (lf 878296496611885096) (lf 1153049061244076102) (lf 13490004101)) (node (lf 3288719401) (lf 7527082324569524437036) (lf 3288719401) (lf 3288719401)) (node (lf 1089988771729391762) (lf 1071941933532561430) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 8560262104693537964044) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 109964249694280) (lf 98966046916740) (lf 98966046916740)) (node (lf 532535) (lf 7896125296833490157620) (lf 532535) (lf 532535)) (node (lf 2056395) (lf 140754334122032) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 9002803822876323872788) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 698139315229851656) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130534363923857512) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 7231916400593078714404) (lf 3391803) (lf 3391803))) (node (node (lf 128104984289417) (lf 1134993975838146590) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933703852041) (lf 738675560569667598) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 8560081958509419560968) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 7305793455477668479024) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p36765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eb2927c4070bc949363c38802a49705a40df479b804e120c8f586670e471c8c3cd5249900e1fea923d1e7248b1ae47db52438f42465a90ec59524394906058808901c2394a91fcfb30d663eda91ec165009e466e2dc919aa47717ac30e52398722009c1d5521f80a2487c35880771f6a1cdc16d87cb0eda488a91bc49305aa049a90ec399243948d62ca83b8a46716e4918d2111f6948be2598f2aa44f489c8f3522d84320ce28c4d1890f2948ae01391eaa45305942dc82e10349489e2e0839b08160f64912c4a9240d4876022921ca44705942dd81a4a44316dc8c2521f803e009c7c983990b2a487620883b8a43709340d152198f4e48040d152178f0e1ea48cb5215807a457a909c3930b6e12541e352118d5a3eda907c25f226948363298686a1af002400a90d6a41743f43d0520980de481e0998f2aa40b0024901c01101f548063e5876ca3ff13cc22551fda3521e4a8fdc56f0c6547be8f78076a3f315f42ec51f7a3e217628fac5d923e71bdc8f8d16f0fc147be0118ee701d6007c07d51ed849e068a8f5c3910b16120c1d551e98e721e1c3d486f6a3cf04fc7d543c387260f0a25ec39b081245e225dc4bb09e212f232bc6570b3e15e28f2c4850755478e2cf917aa3c30e6486b51df8b56194c3438493093612647cf8fab073601c42e783d907b610148ed840d1f261f946ef87cb009a009c39b8076a3bb0b8416951db87b610142ec85811f25476601280211ca5475e2db849b078d47560ab91aea3a71f2c39b51d180c20212179c5cb00ca0f62178c2f1064a0bca8b1c16322c50b4e0b282d2a39f00e48e6c0650109472e0618124a393059412681a3015a471e3b491c58ffe1d122bac5750ad2470e25483d8a383002c0048120a37f002409142d38b5e01640d242cf85a60c7416751bd8a5a0f2c25a50fb80e243ea884c37d221104a627684e706f21c02092c1290022049289cc693227146ee1ae851f22a5188e21284628c3f188c2af861e8fe3204c3bac7f10ee946e62d685d8a36f168c0cb51b585d2080a8d9c5eb0c6546c61ba82eaa35f03ac09151ad8aba157c319508ba116421c31a9088a357166c40c51a9900e1e7c37b417982c600ac1158178a34f03ac07f5017a02a405c31a9012a34b05a40e0c5cd038145461b79150a3470e6428983baa343208c3c2c3190f221e128cfc3990b460eea8cec16b0426007237ac6f50c6546160289184a3370b6c0d25199802615e28cbc5bb0def0e4c1e2426184c21bdc3195195872601741e3475f8ebe1fd63f487f4a3270a9419c5191808a03ea8c7c1690b9215e28c6c78f0e65128e07984a308fd462e29484628eb701dc3ad918990121cd28c3c78f0fc11ebe8b787aea30b0e4c1e280770f3e460e4038732a30310041f38b9ca2ff0844135517d856e315a3dac8050f6945ee1cc841322f300ec1dc51778af21b4432d8502901b058c87a817c8e53203439487cf0a7d45d61a086daa2e7142c36c43a987220ea28b8c393078145be403879ea2db13bc280844ca2d70b6c51d516982c605e236dc6c90db51b6636486d88cb31b4432c5167872216041f983a8a2cb1cf43ae46598cb2140a8b1c2b70b0600bc0bd51618b020fdc2ec515f81d603ea8aec53706fe1c0a8a9d1530a7d456e367852f0d461c028acc14506c604240a7513186b644c28abc3470c121b7a8aac54122a70e143e987d50f194546108828d04e11fb628886010fd9453e1b98702a29b127c8a5c72b0ea11bae28b86eaa29310ac36985330c521c0c19385f482071b3437486eb0cae16642bc40fd81fa002c0815147808a0ed238fc0070e3e1c728a2c5410de2450e86587cc8e9720143a5514186fa1c1289fc595076544f62cb81f10bc944ee2c18178a2730de437f5137894e0f6289ac1690b8607d40de42ad855a0ce2899c2a505d944c61a08384a25f011407f512d900e1f82895c0eb024d1c1636787048ef71fa43bd47f78732059c023801c8e471c8c3fb4c23984a308c2815129a2461f8a893c5a3008e0eda892c7cb0f35448e404875aa24303b419c511f81d6010c3b1c2c701fd1c9e39387628123052c048511d8a264436212844c8e9b44343a6511b8c4a09c2398c74d0e621f342a051198b3a187288bc6cf038217242e68704a22b17340df511382d20702888c0eb0241443e0678270a21b206c3e6510ba1f21502884c6cf0a6618c4381510782d2173c0e051058f2e1cf63ff873ca207144c22651018e16185c54b50ff8d9a1baa87ec8090f2943ee2e781be8f6f206c3db4773901e1dca87cd0d30f9d1ef63ea87bc8e571cac3dd50f785220e3a87ac79b0f961d82879c34b21d11bfe36786fe800b00140008581075243c62ec90ef8f2a20243f148198bd6186a3f5c7eb0c991fbe108826c8fd7206440d87ea8e5b1cb43f750eda196202a875c16b02da0ce2874c2110489439e36683530c2e1bb2872c17f069e08fa871c39d073e140a870c477093d437e15290daa1bb0d044d450db84220d3c19c50d9a1a61e2a86bc59f07711f663ac878f900e1d92397c72f0f1d1c6e38d87d90ab51de63f887788eef206c3bb50d581d600723f6c64d0dbe1fb4869c80f101943463c490cf90361d32866c8210eab1f543aa50cb90362062864c31d05d9431e1a78240a18b0e142a2c81910361e222a1c54509ba150a861c42b08c1) (ReplayFast.packedGroup 6 0xf6c8f68045077215748f38f2b095220128f6d28f1bbd1ece40787b2a3cb0e442c091e4a3b70e649525141872647b239bc7371f5604fc6ef47e78cb2140c079847e8e6f377c91992250e6d0eae1c883aa8e6f377c39b8049009a012c79592511d351cde904873723de377a39bd233073645047c18ddf037e1ce439b87870092013c026804b0fce3dd47958e9b0b9e09741ec81c11f6a16ac8ed4737a4660e6c8a08f83037e1ce439b87870f961f9c3b6920900de48fc7da85ab2336476c7ba85cf07b148fe0df85cb0cce476c2d485af1f6248fc7ba526982ca0692922c1650b5e49aa91ac041246948ce9198f9e878b0f148dc523f84be070290cc16524b2095c90c52339bbe014490492330f0e1ce48f741c180da05a417481c0a46b0e640df85ad237247e42bd92691f5d48ce3d481bf244f16b437b5211819200728f6c497078d45066ef813f228147660b291eca28348447d58ddf244a48441cd8ddf037e07a409981391e563b9c03791af029a054c74d804b244e0f641ed92151ca647640448077228202ba913c1bf0b8e18f47d8480580de0f623ddc4e50f7620143e2521b8b5e486a908cddf02723eac6ef8f9f02663cac02881bf07de07a4773921523b201dc39c87870fce470c8f9cfb30d6a3eda8e1c57f2371460e2d691f2878b1f84403879f078945068c187409f5b43bc8dc47df8c6245023edc76f0ab61e1c3ef479580de470a22ec45d0a05199e1cd806f09660f620dfcfad247e17041cd81bf07b64a6c7ba8165244e01941ec8493245e4a8c7d592350af616542c985911f263ecc7d78391090648cc0e68f8324223ed432992450b721a1c3fe88090fb61e543f9855b075a17ec3335245805a037c72952339f5a4a6c7ba92331f5a48d42c98fb325463eac2ca8f9309060e442c88faf0af64a6c7ba923f0b8206fc1ed839b244e01941ec922f092605949088fb50ca61a1c3fe880110121fa43ed87950fe61dac2ad8667034a17ec00083aca46b48fc7d685c1037e0f6c91a81c30bc948d694d8f7524223ed42dc923f1f5a17040df83db0736489c03283d9245e124c0b28fb70d663ecc329868710021fa43b581a50342015474d845f1f62093c7c181ff0bc9489e91f839b037e0f6c7d68ddf244e00249228fab07f248d2913cddf1f5a489c91f52a5808a0ee2926c1d3009e493294dcfad247e06fc1ed92a31f564a6c0fb928700e24a4a8a2c51d22894a6e6ef8fad247e01c4913523fa54a377c91f92a91f5548fe91f92a51bbe018c7ba80611e560b647cf85bb00920e4c7d686b10d6e3ed47d9849b0ca61a1c94d8800a55348fc03081371e554a9691f8009002a3e7c0df83db1f5a0f8c91ad2351f2548fe7cf81bf25463eac1f68ddf01c63e0c0df8fab07be3e4c7d683db07da377c9528f7500ba16ec0e692111f6a125416d919b0ede1e1c40186870ca648fa908d2111f594a9e2128502a54b00ec234c1f70109119623284f308d14a8e9228faca543162c244866ca53f0534091529d8076021294dc7e90f4a0f2294cc0b1252f201c3a05295811202b2949c03701094a460a98122a51709340d187690ffe1d14058808925154a3e09c8ee68efb206c3be8318a4133cac8f3c1331bbd06fe0df91e700ca48246ef528d8bc215e28f3c1bf23ce3eb2945c0dd1ca549be8bd8f92a43f0384123521b82ca073c90d52078a5215428f3d1e700c23cac941806300c2105c03c8f751e560b6493751e79f3e377c8f3920700da3dd40e9921ea477164491d52898aa61bda93ec4891461491e16c9222837f491c6ef8fad037e103c93e928b23864a247d550fb82d243ea945d27d081e1c74795527d8b820e6c20783d903ee07fc7ba8f83245e49f42598fb50b72059406e80d71ca63a6c044824d00aa069c942d1c7016149f60fb8f750386124c7958059026e3eac35886b71f6a3ecc926c5b92336194c343924d0edd48c634c82f08e3b021401b812f1dcd06fe9238ddf1f5a3e7c93e92310bc6176c20b8fab037e3dd406e8e5301c6035c7c1871d1d3506fe0b481bf037a0ba41258fb501ba394c06b8e9b00ae49de0449276a4633e7c9428fab25163dd494492851f56070c918926780ba499a945cfab03ee4a260428037250f04f4773528587261ac435b8fb51f66194c9428085038607dc7ba921780ba485c8cd5285803e00ec01b8f931dce162c15d848907561c8c336527d9e5649f420b9283826e3eaa940c0e31f0549fe1a5823ea4fb3e7c795805b026e04bc7d58ee70d6200dc7da8085038607dc9308f74a4f71a6425d527987320ee293bd27324251c760e6871ca4eb1bdc939c0b124e347143d151c989f213cc25a471d8b7601740b28393049a02240d191c90ece1dbc0a688090f0e1c743d483c7092646bc0918ee701ce00a4003526f9eea038c06b8f831d3607341268a3b143e46c41ba832d04d549b606b8e9aa4871e54404805d248549ae16c81a4a4d311241dd525d8732010492e5267a42648048cd5265884a119a8cdc165233548be16d82d9245e3ed28e1c5c10736102c8e1513584ba44d2931c56b0ada0072930c39305c2475c9119201a4021e9a92fc39b0b220104203925d88920eda92dc4470886140a90bd2170edd44de1cd85bf081644da92cc5b30ded495e3448578a4ab014490952538aa64612928c1391dce054c8d75247a48e)) (q (ReplayFast.packedGroup 6 0x139c88051359f02191c7d1512d8a52188a893c2d50249445e1fe83e51f4544562e783d8a20f17041ec510189d6118a3f3d0e30fcd1e6e1fc879a8fdb1b243f6481b8e124402407c5af23dd20262d99218900f104494e4801808e467a3f4c169222d1f76025921a8fab0b6c92646578732195a3e9c05d24c11f2e1c991d68f93017492347c782c644ea3c8c6c922ad05460a2815082ef058c0bb417d82c605f20bac16302e905ee0b1817a874b0e441d243a787220e9a1d6c3910759053e0a2814e834f05940d3419f82ca067a1e3c393078d068e0b281a2834305940d046f38d961bca377c6cb0ddd1b7636486dc87930e4c1e446df8d921b7a378c6cb0de11d5e3c887568f071f543c147ad8faa1f4a3c3c7d50f591c963c387248e731e1c39c47218f961c823d3c7cb0f4d1d263e587488e7f1f2c39f4781901e1e0238cc80f0e311f0640d87c08f8b1fa4400473b90121cea003c807000d156e3ee855a89cb1f2427247c38f8a13923e0c7c109c91e0e3e384e48f031f0c27243198f060c623bfc78106311c663bf8318800f1c6400347218e42001a392c725000d439e2b7861a9f6b015c92c457580de15d27d9c05d24450bce1cd82f29f630fb492a4fab82ce46da0bcc58902f1128e1cf84a29f3f01748cb46eb8d9a1baa7c9c1e122c53e0e1cc91469eeb1b3c8a74f2b873244fa773c5c3227903d60a480f48cbf1b4432f421d82d6087237ec6cf0df91c0636787008e071b3c38141bd82d206f20ddc1690375065e0b38196832b059c0ca419182ce06420c9c167032506e60b481b8876b0e641da43bb87320eea2fac6d30be91ba636686e88dcf1b3437346e58d9a1b921ecc39b07b111fe1cf847e82b3051c0ac46ed8d9a1bb21dbc399076d0ece1cc83b29d3701b488a47df8a661f7a333c5cb0ccd394e0349134900b0de48ad47ff8d9e45723fec071220d1d961cc91268e8f145c873474580ae017474943b9865a0c9c1764095900a02547cf83b900ae49b21e0c5ad072647dc1e04741873245e20cec2c5234d02564028095033a1d1420687408e8b201404a85cf073601841ec84a90e833eac09e8ee7037f00dc8af41a5a52e1e4a0cecf75037e4a3c0df88050e8210247c9840d1f560f6c7ba85af012a48248b08ee70fc203ac4038765037e16bc0b28805012a01841e5819d024606940a980551d351d067ba839b100a025403081bf0ba61d0417983d91f6a171c7d887451d361d1c0059290816f02dc00e4741812a12cc7da84a91f56124c0df8f750b5e201403085d303aa48bc3a080551d361d1c01d80371f263b9c3b7c3f724111d1e04280d904051d060df81d50e8216bc40291ef23360fdc3b78f930f0e48fc401920d1f651d160df81d500aa095c8cd87690ffe1d1431e92411f051d0640281bf0afe16047d9923f1f251c763718716849316bc0b291870349067640284091f2610347d583db079606fc2d782d5100a02540308127024a03ac0a68ee723be48243c9819b100e1d040618e9b033a02d204ac805037e3cac91b8063025e04dc7738fab04924a4c06b81c31d36014c1dc8fb71f6a0b7489688051e56092406e8e5301c63e0c06b8e9b00a64aa47c9802d01121ff440088090fd21cec3a380b104fa0252124cf2b026e3eac40283db081a1c7402d8f9e8487090c18f8248a47f167c25e52379e5620147ba80e31f0648fc74d81bf03a2201402c85af02ca4a2a91ac0e3040547ce01d84090109479604480b0a3bf00c48f247fb8b56461c8ee471d837e20141dc8fb71f6a16ac206926b1e5601948f78f750ff63e0c0f9871c8ff720147db8fb505ba06fc2d5926b03ce17643f088070ff644b68ef91f29f6f10341cd84a705e53ebe2f58618878b16b491b912d23710ee693783c51f564a1c40283b9037e3e0c0e8925d1e5601847cf85ad078a3eac1f5863d1f6200dc0759237100e1f842ec91f922c2470c7db857b1f5e3e4c7d986e10bd60e6430d80ff246a4a5292ec3c52505437e2cd925c8f3f0dd486f43c5900a4a040df8f9f100a0f141ed83e125363e4a1dcc1bf1f3e20147ba80630f3e0f6c1f08f93073200ec04281f307723e0a955c0f1024d4aa6402929b80760e640df83b98772166c3218fae8f3f3dd43cf8ee7078a3eac09b929b1e554a561a7919d047d0f16402928124d606fc1e28f9e8fe70ac407f479f9eea20140318f9f037e04bc09e8f2b1f5649ac3cf81c1222a0ba4255824b038604948dc814d02a61f8474d880701ba1d0494a8e528f3f20149408fb5037e079c7db813d1f5606fc7cf85ad0726201435a854f1f660aec8e186530fc61f8440488070fe61e7c95083c71f26124c20984daa54b1e1c3b7524583aa491291bc16507261d943cf81a5246e0f1a951c493024d4a6e4028fab1f3e03ac94d87a70f961f9494081bf07d616b40f391612372470c8fc863d1f2615ec7d98faf1f620e642f5912f0ce6463a94dc80500c606fc1f585ad07260f1c90984931f6a0ba4093528f83a23e0c937c0e310090f162d6839303ce0f12935c805037e15ec2c0926ea4a31094228523f81ae2012919c03b08264742912c5eb21854826018916121de47928f7c1d52336461e8c385d8a22b05a417491149bbf13e425f4805837e377c0f58804a3db041c05751e7884a1182402cddf037e1cdc1fd8f930732100c7d583ef1f3e) (q (ReplayFast.packedGroup 6 0x3cb6528810d14753ba629a837702b13a8612681a29d2f04bc09b8ee89c7b1c9474b8e8f012a3cb4750929d1c7a4874799c12f1d113a8692c8e9f00ca497431d8ea09d2f3cb439280951d2e018c88a8f3303ee0214949803b25661ae48c3812f1dc93cce74b8063222a3cb404a91790076136c92383b49d2f025479691971d2e1c9435c8f3324aa0f748e38f71243a04bc76f51c79e5a465c74b86b901c63e3c07181cd238d495635c8fa8a48300ec2ca83b6a38f1ae43928f3300a63ea42dd87c90eda1e9c1e48f8f0216471a74bd1970e4a02549368e9701c6451a74bce9724de014c06e80e32482495494dc089247d49be2d785bb1f4549b67b983e71ef1491e2a38622a483395c1f38e50a32f02543929196a47f09348ad519780ca0f642d3925d220e3cc402980e30406021401d8035248e49bc9208089049a02c48e28769228e068a798cf2f0c763cc2796c095232e3cb491f8e9d253a0f9474c5197a4da00ec0319115010a07dc88b4f2d812a1c948cb80e31e594a16942819e9e5b4ae494d8f2d00a64b041f28f770b761f248e3876d0f4e042c1e452c1826e3e828cbd26d00760194883808501c6465a8abc0571e46455c79252bf9e5e191c79252bd9e4601547948f2f1e4a07448b152bb85b2486a95ccf8507ca3e0295bc16900394ad62a983a8a5673ca41ee8f26a41700b42d691b724160f1a958c02d236e16b48fe52af83e6018c89f52ad9c8e3cbc7948f270b5a015c01691fd236d49b689d8065220e49b47ca83f31f714aa62cd9250a53b0194883529b9ef60f947c281cd1eed4a5629b81589e5b3cb41f28f28a50310a404851df992a325c2814e979e5e0f9c79448478e421db2392c09500c2211c005801f007600d401b872523be048c0a692811d2e038c9478e89027a3a7435c8ea48e8b1d14749921b1f3e16ec3d492a504fe069a947c057250e4a2474d85c3037a092c05a8743238a43f43d186f70aa616dc7cd8e59251710dc1d4528980ae392c7b89283011202bc90cc743238a43f43d1928907513a5e940884700160184091814d024e477c3929107006e00d401d801f012a3a647288f911dca022421b80e302ba3a5c2e181bd049648641d38793252e02ca926c5910bc9486624284db1f413a5e16a8f7b1d3239447c08e971ee5477e0308725220e211c01d809522761ae404a8fa9230f0f747ce4f7b9ee607347c04e978112015412692189c7b3a641ee8e968e4b4a047bd8095108e002c01d8035249a007c03087251d3e3a6471e8e97236e1e4c8b78f9f1d264576323863b1d2a44fc7504725a5020184423800b024e0b54091814d1ef6025401d8035249a00dc00f84650a6a038c0ae862322ba3a6c2e481bd0496477c8c380570e4a02d42d691c50f461bda8efca5308e229328aed15d23be015c9438e4b1ee23de404491b7034a02ba943c0571f3e1e8c8e280af016a02241268e4ca3bf3e8c7b981d11f0145768ef8a4d24364a0a7bdc095108e002c01d80352502493403083d9222a49742d38123024e05341bb853501c6119c13984251ef63a7c71e8e971d263a5421b81d114993dee8ae928725063dec7b7825115994a1e94581d1049a3e5c9438e56a5173e2c7bf8e4d04ae4a1e21b8acca2bb457452691c725054936030924d24de45e404483d9222a169c92380550246049c0a682d501c602bc92091c5049a1da40d352839c9610dc7b8528180fa211a8bcd1791f460fcc7c8526f9cae0fcc727526d87fa0fc47cb526ba19e053a8aece951ede3e2c726805522b9498602a824d0b5e068a92ec5c707b1496674f83e71d3149567c083e71f0d493674f83f31d2d491e7bc83f31ee149067c383f31efd48fe74e83fd1d3d471e02a824d0346471c05a52378c8e18fc7e1521b9f3e48047d950c9a1920e3a90cc0ad238e067a8efce991ca202247b98f81049a01548ef80b101d64714093876905aa067a8dbc43722cd45e61f383dd1f2d211e030808500c246dc42381ff03ee03748bc910708ca16f48fb9218a2f3457c88381c323be45e409e91d78e8a3a747c291631eed475602b9162a29f453c7cf484780c2475c071820302d2475490d8061012a070c8db91d701c603741019135108e0ba4092815d09b5211e91b872587263a7c7e38e571dd6015c2db808900521bdc3d187a9238a02bc0a6812301ce211c39252378b5a191c7c78e950d6a015c7c691c38dee47c48e1522f8b360eda911c0290e3d486e03091d701c6080c0b491d5012a486c3238fb9027a3baa90dcf85027a3b828ebc061222a48d28dbc06123ae441c8fb84650b7a46dc90cc4db0a8e0574231812502460e7421582ab003248262f086b10d6e197c2bc51f789e213e423151ef86ea0bb28efcf811d323dcc7728e5102ca093402a8029011202c43a191c50ed2067c0d182d50aae049c073871ea3ab03ac8ea8463073a10b400e51d7a36e02548eb83e709b6153c7e451d7a36e01840718203222a136c2a78fa8a36f018404a80e3232e441c89d919f8b2a49e28cbc203222a445a8c3cf8103ce3e8a8bcc7451dc23a2476f91639f3e16ec126914ea2bb022412b915b8162471c0d15117a22e3e841f38fb8a2af3e7c2dd824d039a453e3d492a50345451e8a38f87039a3de28a3c1d503ce3dba89fc25f227b17240de513ba2763e841ee8f94a2770fc41f28f90a203) (ReplayFast.packedGroup 6 0x2bc0d280ab082a103c7c881f700c60374728802d012a10dc04485d3020e170c0de824b07b6119490782651f0244147d285eb033a3ca4029890109063e9c3598fa8833b16440fb806301ba103c72884151f22325c64a85d3020e170c0de924b06ea105c1ed80951d360b8c19c807f074e067407586bf01f21b8c3cf861a874f00b421b8ee5090a0e9c3cb8fa90e7a1b8c04c821f0c353c9e05581a5081e119272bcf95092e3c9a480c089086e24023e5c36d071d1ec629f87810f9d069604a8f7101560f6c05780630f623cbc20987cb1f0e3e5c02b92370b923f2404180dd037a395c1258089005a10dc05881a50752162c35a8fc48f97015c32380dd0f953f062cd8fa388920eea797cf710f62015c057806301560f6c7d18fb91f0e020c06e8e5701123ed47e185c9037a492c12580b1238a1e8c1e19213092e3f1c1748f2e9f6b015c7da825124e53e8e3d880ab1ee2015c04a80af00c60f6c2d686f70f4647147d185c9010603740de824b016202243238e4c9f470ef42324f738c8e18ec7c54f718f620ef4057806303e644fc2324f23854a0b22751c5cd03791ec60718095226a02bc74b90fb00c6173c0de8375015610241cd80e302d20f6c04a807f01ba3a8c64f8c9d1f2e3e1c72b802d086e44147e0923708ae099431586310122007415583391f920e2c37187170a72447423a86190f6215ec87e83a89d4702543238ea29c8f04dc7234edf9e4e393c02991e49d473dfc726808913d600b421b87970e7a025a74cc2190af13a4e27884f908cd02d61a482ca816702d400180b29c971ebc37b47a189ee140423147438b5a16048fa45598ace18620d3c53502b102362f9808d0439041e0838fa3082e3e82083c40d081e3ee2057c0af012a02ac0718e95034e3a7420b8106834f02bc74980950156038c0d38e991d2a0f6c3238e9f1d4a1ab475181cd24cd069e74a840f020f191c74f40af81c602ac04a81071ede02bc7bb8417238d02be04a80e3020e3dbc3a1805701560f6c0578f23092e0f0c3d087a30e7647140d3841501ba3dc47259283011200b404c827d0161069e04a810701c6471c7b740af87b6018406e80af082a471a057ce4b00ae3dc4941802d251205348d78edf090a02bc1d3855923f9041e3a1805701560f6c7cf87a9254a16ec083824d034e1e8c8e280b502121d0c02b80ab07b63e7c3d492a50b76041c12687a3238a02c40448f7322ad449e06e8e4c820f1d0c07180ab07b6449c792920d082a3dfc06e8f9f0f42059402b8393250e3934044802d020e1c7a906c0ab07b61d0c7cf87a9254a1e8c8e285bb00ae0ef4071920d049a02d40d38f7302124af2906c0e301560f6c3a18f9f0f524a947c38057077a449c92292bca24f3e7c3d0816500ae0e4c03080dd250e39340a68089235e048c77080e724453dce89380b48e87038c05580950e863dbc7b9840f238f191c7bc51058b0e0224016822913f3026488283a88e87025405580e3238e44d420a8f911f020f6c4fc824d00aa1d0a8e3c05507b61034207840901ba471c72a8fb91f0a02242d781d1247d471e8e38647049a01547cb8e570e870224016843701621d0c87e873b075202642a98285247d471e7c38f7f1c9a16bc7c389eb21fa1f8c8a39160a36f05348cbc53902c1449e0a69127034d461e21a91669f1b12141d34f7b884a112a799c37906713cc628a86e49e5b44049034eef8b360eea775c059248902be1c88089086e02bc3c983a6815f4a5c00380af01ce4a7a3fdc5810ff53a5e04180aa9c7b1f84392d16f1f3d09e62c082488157025439280ab00c609e47478889010a00dc799488983ee07cc8c38e9e84f302543928e3d0156018c88a827903ee021400f803b006a170c0de824b0f4a00dc74b86b91111240605881a5074d22260978eee8f4b3ca47938e4700ae022421b8745a43202c213cc0ab00c6445471e8725012a1d1402987a5010a007c01d8035006e09e479680e30f96079c0978eea8f973e1c7bf92b11c9909e60298fa31f223944772839113d610dc04480e90f261e5c94b80070e7a24044448099021602b407182791f011e9604a87251c7a02ac3a2805300c644540e181f3226a3cc47c680530c8e3dec7e485b70f96126c16e86b50f4a3f143e2920c9f1b04dc3238fb89e6304dc7984f7b8c8e3f1c3578fc89e633e1c7c285ad01ba1bdc72687a122de43f43f089eb1efe478c7c68b1d8afe17624f5c02d236d1d1603191150e8a021401d803525591d160f992be815702ac0718e951e624a7474c8e930e4a3a3c71e8b1d1e5a1d1416a810d051227ac0ad8b3c963b070c95d40ab9e621c940558f23026e465c7bb40ab9ef6015c1c987251c7a3cc40718b1d253a05942dd8f9f0f421ea495291c701ba4a1c084810708ca069c2de824d0156393438f802d1efe16542f251d78b160eaa8e3cf9f0f46471402b8f25049a02c4044915781ba391a7bdcf31253a038c3928f291c7a2c747bd8f2c963b070c58e9157257604dc8eb91978d723df258ed29d1e523dcc7c0824d00a6070c16c819f0ed24714058808913f3037472849eb93d627e40848b1c93d7043408589ea9e6302547988e9f01c6461e3238e94a2f349a490083c69e6338f43928f31246a038c8bc92bc9e6338f4392809500ca497491a80e31e6245e68a38f2d9e5a3ba4528810b1399)))) (q (q (ReplayFast.packedGroup 6 0x444424982d522f1365e797809705c63fe47b58d912575365604b80671f85364604b8f2f03863a74171c06905c5025e7e2809684ab16bc8b0409784aa222471b8ecf0096025c832802700ee1cd489192191b22010c7e5858f033b06740bd4d91911238dc90c813322be3daa12ac09720ca222489a8e36812f48646cb8ff9111238dc767804b1b22365404b8fc524aa42a490e90b31f5a3f2c0128f9b04a7160c01285af00961cd439991230f1e1f1c0bd87dd08aa49a4151834304a609547e3c77d0ee208ba7d6cd971ff248640228fc524aa42a404b8e851d9e168c94f927921020f6c8ea8fac9f8b365c74ecff91112074c71b4763a17242f204bce9d2166486402287631b2e3fe44448e3703ae3b3c044802100960ed421780970e6a3e6e93a8076812f222471b80210e76025a3b1cd971ff2222471b8e9d216616bc76781d707b64a3c399878f009649a48e987e51b2e3fe42d788891c6e075c90c804505b23dac2ec80eb0b0615fc7e5876321793a764448e37004248640228d971ff248748548e9d210216ec1f6918503923f1c7e54e9da432165402292589d2f008c1fc8e9c9b2f222471b9129111238dc860903103ca365c7e580251d2e42cc767804b1f361cd4891813f027242a4790921d20ca48542c78f911d091fce2c787f29b2f222471b8e972166365c6c981f11f863f14021920c9d13168c0238e88a563010c2d082c703294ab602083b4a53f101493c4e97a1823a5a94dc59f07754a262c18f90a1834304797825f0b92070c94481bca1833cbc86090b3241e4a260368fc39f863daa860cecf111238dc8609275111238dc02592891f96009403b52899e5e097c2e488891c6e07b40de806d22514306797825f0b92222471b8ecf00961ccc8b790c11f9607b494d50c1911238dc0128735224647f485e92890d6a430294dc1bd00e242041f79226a51f00840258076a513495485452878952101488a52838b46011c93c5277804201da252d1d300ed128625284a10a0549d6200909ca4e7222403b8e36a1730b1c1dd80a3032d3cbe85c8f2f216618ec84e5271808a478292cc40724f13a3e0f88e8e88bb116422e51d98b6a47628fec2b924b13e6e4448e3700ee47f4840909d07ea0ffc83290a9243a1e547cd51fd911238dc1f683e323f949be217926d8b1e0ea28abc5b50042455a92cc58d02f53cbe7979255911204fc71b52478b1e4a2a922c5b300424612797cf2f215148de2e085e4a4470a9417752199e42222409c8e36a4271c94399520d82723c828fec13920ca42a490e8f20a38f0b6451d515d8b6a013c8abc257228301dc8c681a2a27b16cc8c2513587ea4272894c1331ed53f1e0e188891c6e365c6c98fc31ed63f140e98ff89f8b01b47474fc3911204cc71b4fbd880e0eda7dac5cf03793eb607090309f4f0fa484e4f9b9ed604bc7904f9780aa4a6a7c8c02b044a45a27b8c031056e05ea64bc05905b249a2444cc9711123cbe35c90c09d2f3a5c8184f2780660f840bd9129237122264448c97992e42ca76fc039010927e61a790e8911327e476f806511123f2c01c840f01093b96051844e93f3038c81888891f9607f44fc4edf91123f2c85490811e5e42cc1f580dd1dbe070c0f78ff91dca038c8ea90309dbf3c9c4448fcb00723a1476f8195069e3dc276fd0a921023cbc85983eb0b5a3b7c4448fcb0072168c2d09065217a00b48f5879322de041c8e88f6a9ee33c9c07190e92152420479790b307d63b7c4448fcb007240c47c68ff91ee23b927c6c06301093dc60e8824d143d3cbe84090a91e5e0f9484e4f2f9dca22247e581fd0b2e3b7c84080e301ba40c474280891f6a42e4794c5bd0bc93c9e4448fcb0072038c818909d0c8e42cc0fe8eed8b2e064a76fd0811dbe020c03d83db11123f2c01c80e32062365c6c984191d1e3fe40e691d51dcb035c7674edf81c640c420a89f99d2e42ca444d09d111227e254ec4cd1539222676f8889216600ec8cf4edf81c640c420a8647216527e683280330b1e42a4071903101ae0374767909d1d0a0fc41128437011227e274fc0330b1e3a7415b879d0e4e05ea74ec48507553a5e323909c9d1f170c2cb8e89a49606f40ca879f032539662d181949caf168c0c94e4f846e064a723c52d24c9390617882d9147d325e84e88898c8e22223f9c0330fe605ea444c0e3206111562d781d70345113e22784eb08a91e962dd805d049e453a3d1c0311f191e5e2e780c503791d162c08fad13d50e9e13485c9222502de07580b7235d0b8e134913c834b0ddc177419d856203f2083c05b228102be33885788157041c0d28e8f015604dc74e40ab820e02ac20b8e9f012a02bc444819c834b041c05780ab012a3a5c0d28e9d027a06fc74441a5882e3a7c0cec06322b9041e05781a503ee018c06e85c3037a092c0558415081e105c1ed8095020e015c0ce82e3074e39540448437005a1d121d3c06303ee170c0de824b01ba0b8c7238057011200b405887a5238a125c3d183c285c7015c72b8edf24e20f0a0cec10700ae025405781a503ee018c06e85c3037a092c0558415082e0f6c74d8f27241e067472a8fbd011216dc93a419d80ae067417191af029a02cc94791c5005a1e8c9098e5885c70b8c09e8e4085c7015c044802d016224048e284850f46484c776419d80ae393c93b8f9a820f) (ReplayFast.packedGroup 6 0xca4277814b25fa4c1c8d4826b26324c3c0b387f7262a0074229839b26362f3c5e08bd717b601548b183e107c62f9c0fe8b76a63708a499188a0a61f0ca41908333048a4bf48d4826b260e14040a484ef02964c6c114930f114200741cc8453264722c421e932199660934605531b979e2f045e5824d044e2282987d30704520c841998245260e46a497e931910fa159428084f709de114423188b1261e4c4a98cd2fd0a0213bc98d845126314c7e27b931d8736118a98ac14902964c5298dc1c3263546a698383210666091497e850109de11448d481c326324c6e5e781c503a22f2c7768be6a63305240a5822911624c4c21c87f71976071404a51a988be05240a59319045222c4989843907321fdc65d8d27003a02542dd805d0aca05e41db875907b646a298cc64517bd4c5e8c68076a62b064c0b38563003922c60a4814b115e22c400e5313a62610e421a8bd6a6272f7c21e8d06a6134c240ee81d119114c2664e81c519854c1e1908333048a4bf40a4814b17d6331c983801d02ce15946508225038a21f49848d15261e34d42dd8beb02ce3284112887d0056159498883b707b646140418baca62314042778450a61f1404277930d08a20eda986c409080e0812984c321066609140b38ca117d6089428084ef0742114c98288aea60f0c84199824525fa2fac28084ef0732114c68a9309260e3282984ccc7073634d42dd83991a2a00b42b1819303864c246bc81fd175a0f8c8c253098c8e354a97ec501029213bc0a58169003a0e641cd856308a64bf45f58d151a6a00b49848ca10326070c0f781f1175a35e41fd930b8b5a4612984c3991a2a4c1e11288b1260b10dc6a952ff873234542c78225005a0e6c69a887f03ee2eb41f192fe915b0e6c69a83991a2a0f840ee87c7115a21fc3b0808323a62eb4981c05100ed4bf627785010732114c97d84ef0a020e64229822711624bf45eb843517bd4c0609f8be2a5fb0e6497e52ff80a23a7297dc56307324bec11488b125fb10f421c8d06a5f705245e5819303de2ddc09c80fb178522860a4814b1142227c00e52f9844e2f2a97bc13917853a262e780711d114bd61cf839b096d4bce2988699023a12e22f8c6d30be2140a978c16b02d209aa977c11502360072976c2c7032d4bae10b82708cfb19d433e857889e713e427984b8a5d30544973c74d0a7d4b9686590cf06d64b340a88625015211aa6efc52d1bbe11aa971c42508a54b868248e1f07c641ba8bcc6c922f1123623b84c5091942ce18f831b035642ca0cbc5a1032d4b7e318826ea5bb0df4139c6910a5e1c02137c273064e09ba8bcd1790dbd4b6e0d492d9877209b296bc71121fd15162a286eea5ab17340dd52d387aa188a968c34d21fd2046333911505d91ed63da8810a59f189c966c36b0a4a1bc2965c605169d4b262168090a58f16740c951fb8ad247ea962c5110dbd3f1e1078fc6a23702a488d52c38efa1dc411652c18a663dd295fc59d0321204e34987008eeb083c40588130eee1dd43968259045a072c325422f841e09f411747918a221e4295ec711257319e437452b38c4a1bc23dac7b509194a7621680bb012149d60d991b0a4e70d7c37752598bd6166430c5255868a199436e47bd8f7a127a906c09f2419493e108828f018a18c41be8270a433189c378520d813600728f4c29902fe08028ebc2a5059947562cd9278a2f31e0c40a51358d0204141785129835e0baa86ad0d90dbd43061a987110a2a1ba23c3c787087d42f62e481baa173432c37850b3817a09aa854c17f059542761e98578a10301a400e4f6b8ac23daa832c06f22211fae3f586f0a0c71de412c503186d61bbc86681509ff30cb41204fcb864e09027e2c6850ddd1ef63de88208f0f1e1c40a4fc38b4206427d6c045245d3dae2b786189e73041434082ee9bdb06a41354dcf8b2e06426e4cf391b9e017402d8dc89b9f3ce46f680591b9d3ce6026804f00a23ce2797c58f1f213c860ec87629d0b00e40c94e3783b23e426c8c40f253922262ca924e8eff164c2ca90628ec700cc8fe90f523d5054e03390d4812f3dac3b188891c6e025c00f8025004e3f2c832859724f1025e0a98f2f012e117c84088891c6e42741f4877f1b2201da0a9cf2f012e3dac22f9081111238dc84e83e90efe1d8c0a98d910e6a1ccc87e912322de3e7c37b8ff90aa607d40f890311f963e4401291fd22d205ec74290bd043e0adc0458f21007a47848328fa7875210bc0534f9b8b76068a7b5c7630bc6054a74ec75b1f21365e2a981a28eff3cbc04b88890efe38da3b1c0971e5e222471b87630eff014474e4763812e3cbc74e90b30b5a222471b83ef1b2e007c013906500463c840108e850dee222471b90b307de16b43d387e50efe3f2c2d190b31b222c743b14d97911238dc85983ef0b5a47a46cb43a780d20e9a6cbcd9124e5096e2c180250e6a1ccc891878f0f8e05ec22a8343041e096a3bfc8891c6e42cc3bf908107de16b46cb4ecf804a1d6c944477f812e117c797425b8b5e013c22a926905460d8412d87790efd365e0128d9682a7025c79788891c6e054c22f8fa72101054e797809702a63a7622f908082a7222471b81531e42008c797809705c63fe42dd8d979b2246126cac48923ad054e7978d95012e0b8c7fc8d9701d616ec4448e37009e364404b81532522)) (q (ReplayFast.packedGroup 6 0x241e20892788f372f4c0b38c8d00560c84199823f0ae605a42f380030b22241c0e1933307b618748b6930d082a33745c780510f361ccc03b533382ce0c84199823f0ae6164430e927922d9498e16d88ca95c3103c2f2490782ce32340b48caf038e20aa3cdc169195e01742dd8167191a05240a3878f22de041c1e38c65092604ac16a81c71f6519460a4814b24c5179e9998cd915c22e3c99a8ce507f2007c006800f000616445e98ce122da10dc99c85e70bd615e430c86510daa19c467a858b0f35179e6728cd90722164419784fd19e233f435986ad19ea197c67c858b090647ac32985790b62241c3c985e70e354ce628084f70b7a17042304ae1a6664ce49a08ce5082e336401c8c8d006e0c84199823f17a633848b6843712a605c45708cdd07ba268a570c32106520cbc3ca913718ca0bbc67c82c905ba2b829a1c5670c414d0666c8037186e2f4c2428ce122da10dc1f8807f16994cfe1d6879d0e4e3dc299ec13f171d4ce699a9339171e04fc672533b827630da99cd33319b24cd46728037186e12145e98ce122da10dc03e8a58a6674cd49995337801a003c2c8832f09fa4c4e2f592090bc922b635c86e88b130b6c5144003915a16249898cd9008e00ec6468b8f03be22b42c48ced17a64c4c66c9333008e3234115803b171e007c0bc875d0ec21cf48e9933719d2338421c84010132000c03b53378822140427784511e554cd635c8cfca667011461b803b266a2e3a989c58917a633b4456931304564ccc646533582763392999c03900862e3c996c139186d4c4e27785010742114c2c48bd319da10f41908333048a254a988c3f519c14be627b84628b1316244569313175a00e41908333048a4c4468a8beb25f2354c277850108a610dc4a9532783d24c2a989c589115a4c4468a801f17d64c4c650804323514c4e0ed8f2f0ec2449498992471aa54c4e1fa8d52a62300ec0228bad235304e4627473b811202622c4c3210666091445685890e7619145cf473b8e761404277803b08a600ec11493268e77007c28084ef16ee00ec01c803708a62f5c97c8bcb0e762f9c8d493130d6e2f0c5eb8be3090a2a8a8d4cbc317962f5c190832f26211cee0ee87c70ec244948c38bde8b131cec2c48bdb00e64bfc8d445898e7622b40f2858907d22f7a2c4c01f00a201dc39a90fd22464ccc5e5858926594cce00f814902961fdc5eb858726260ea2996d2f922d22f2a994cd2725ff117c0724d5b8802117c698473b8e7619143218d4e8e7708a48d488ad003e0c841998245065e1cec0b7858903b64ca497f80511d3a0f8c1f48d071ab601141688c43057a252a97fd32900e6007c97f80e508be4cb297fc1db0b123e443b091d30eba1cf41148e9d251e000c04c843925fd4cc609c8c46a65b0c841148333048a4cb4997c6b91a894cb669e816f06420cbc69683f91a0601141688c3f057a121c540532983b616247c8875d0e7a08a400f93290132000c74e807301ca117c35b932ba656349c1ff8d2ca6570fa41f68d4aa653076c2c4801f08724c4c99483db080e3a740288d26a65310bc79553258276352a97fcc1308be349a39dc22906420ccc122814902961cec97f93250fee13bc2808453264f4c4c4a9532580e60802991c3a9260f462403b52ffa5fe22b41908333048a14040a484ef02961fdc0218dcf08a608a4190832f03ca4c8a39dc229235222b41908333048a14040a484ef065e052c0f293070e761fdc0218dcf08a64c8e1668a0f0d6610f4691473b85c61cea983c1f125ff191404a473b97fe02240f28229003e4bfc39a873b013210f49835105887a441298dc0c504e14c6606b8270a6232fcc1688489057a2a02987c139187d4c1e6488045256f04e461751a9915a0c841998245235218e495b53058a3e4ba297fc01f0a0213dc27784fd25fe01dc028804d027e477c62e879519314bfe09c813f026630bc64c8c5d008a1e5464883e319294bf609c8c42a5f72f0c0968bc6a56f4be495b803b008a2ec409c8c52a56f2fbc28084ef08a6346421e8952a3530c8419982450a020524277814b0fee114c31c8d1917de10f41148952a2c7170c0de48b1894e0bba456c321066609140a4814b22c622b40b393152352007445892b7045218e45f752b786660ca46c492b704da331c1278838a56f07c431e8d7891630c841998245115a052c0a484ef0a021fdc22988b125fe0c84199824509de14040a58149115a1fdc22988b102ce00748d4816f22c60ca497d826d256e4c1a456d16306420ccc12281490652052c97e931125f222c4456826d02d200741cc931307324bfe5f593051a2922b697c88b10292052c4509307256e3624650824f0056331c0b4801d0ad622b40de8d7903864bfa95bc8a1116214040a484f7029610e46ab8461049e0e6c95b8cbaa60f22840a4814b17d62fbc1278bcf02d200741cc9312a5f34c1c97c8beaa60f08941148ca0a6074c0c128824d19954c0e28084f709de13f4601824f18454bf61908333048a14042778ced25fa2f4a8b1c3210666091428084ef22c633b45e991a925fb1144646822b116210e467051a997a633b41908333048a14040a484ef0296059c3fb9315003a114c66c81c3073610f42c3802d19ba46a447e83a901061e745c78739260546a61f083e319d207f45c7516386420ccc12285010292) (q (ReplayFast.packedGroup 6 0x16441cd85eb231e173c28084ef065e13f487d88890d1a113432f86710c311e5e7da879704e1275e62189d71ac21ae48188ba5173e0fc45ca4d619886275c5de8d2307ea3582818d0311a1a0fd46a5503187f20ffc6834aa1828e05824ebc9d70f4603942f1879693af02045f984f70a02119c3d189d703e21e5a4ebc0810f4644541998321047e275c3ca9301154208944a84aa1827e32624ebc4f70a02119c4eb8aa1178f04cc5e34aa1844a4cd24ebc0a9028e0ca419789d7018a1ff417786a30d022a8465fc5252061310e0a5814907361e8c0b4801d01020ccc19087f7080e011411f8bf318864bdc4a88225256d311e09f8c46982f173c60b80c52225310e04087a317e613dc2808467029605241cd8169003a011465f8c43264a1e540968c70997f052c0a4839b02d2007402283ff018a1ff49988c1786520cbc89b879505dd2fce5f98b9e8f474bfc3d18b9f01022fce31f8bb08f4702040f2808126961704001859107361404199832109de1e8c5e7804f182e32fc226934717ae01dc39a873321fa1e3c8ec8bef0bd64d3430e8619081608fc5f1816723d615e43388bf2997f305c3d18bcf009e02040a4814b0fee4bfc9978bef18c301dc8c691d8982f1e8c5ef934b07ea0ffc5eb8be3243a1e5497d47a3a69617041cd87a3269e305c65d83ff197e48743ca8c33025a318260bc7a307364d2c2e0934f25fe4d546ab83ff1ada48743ca8c16a6ab0c84199814b02921fdc11f808106521894127826d0c7e052c0a487f7012a08944a4534f87b60204001850109de11349a6934f26aa013c8ec876722464d5c9ac83f5265202529acc63f1a0d4d5e0a4814b02ce00741ed85910bca060430f88ad0c7e352c1fc8d06a6ab32ec1fa8cb2a69f355c1fa8d18a69b000c2c8833302920c840a585eb0c3a179411f818102ce00723d1c08126961704001859107361404199832109de0cbc27e934d089a1e8c2f5861d0c3208fc0b385791b3719c432f86ad0dd11e8e010839b0292052c9a78167003a010c9aa804f00ee1cd439990fd0f1e47646ab8d1918a610dc6ca87a31b361adc6b65355a69e052c0a4839b02ce00740219353986604b409d8c610f2a32fa9a7c021269e32ec6598c891e5e4d4687a9246a69f008402780770e6a1ccc891878f23b232947978d18a69b02049a5833302920c840a587f7080e08fc97f934d009e4d3a9a6d34d269f32ec31f8ccaa69b008403b87330f1e052c0a487f723b23294112820114194d2e3cd80811a9e18fc97f8d7ca69304e462553478042009c5eb4099a2ca02629a2d34507da0f8c68653459a060fe469648ad864213bc456532f804a00845e5532983b63cba976c04325d94c9e3568bbca5134a241f183f91a624cbc69652899a0634441f68d0d0d72348a3cdc003264e1e6c1ed80810292052c9a0859b0fee4ca45bb8b87173e089401581dd25120f9c3ae8b9b0e7a117c5bd873b085e0eca994c79b264e10041f79328a6834d041fd84011a0d4d065cf83f317294c9e3cd8081264e18f45d8532788022fea60bcc53025a31fa3cdc0810f3624263238bde8f3702043cd81e90292052c01089090fee305c3238d271a0e0144767c58100ee474c3f291b8982f4bfc040864717f718f46ab490981021e6c48493271d9e4d045fd8c16a683020499ec64701293b3e0f485d30a0213dc27784fd23be3b3c31e804f009634e465b8c0f04160b8a99cd30b1a05305e0f48ecf0c7a012c6b6845f182d4cd60998c5ca66704ac0968c6897f707a4767863d009601340958c7f08be2fea993c021264d4c3628084f708c133d60ee92888f371e6c0404909921202025b7c051078d242609f879b8c8e2e7a3ccc5eb231d179e6a08d450d4e34f2040c081267a179c674879902ce05a465782030f351e662f38ce901021e6448484c10292052c00e8399073610641cc8cd90bce33a4040879917a614042778ce1089a10dc47e4909807600e401b8cd9191a30dc0f08e9e8f37059c41581cb19191e661fe8ce084b716ac2ec40818bce33a412d808103d62e3c01c87988103179c674825b01021e6c5c7840119c11e6e01d8cd907e63382095c149028e12a4091408184b62f4c28084ef025600ec66c8ce1089a10dc49e8081134504ae2f38ce904b6007c6728bd3171e04ac3cd8076920f16042c18cd9008e32323fac18b047d1e6e39a912321fa1e6c66c89eb19c11e6e0238045191a3e4c61b412b8292051c028804f009a33746578c65250e12a409582e919b2338467c84370b5600123ccc1e11919096e12d8ce48cd3052407d425b8006179c0a581490cd200742b2857306420ccc0b3823f0f32096c1ed927884b73384674863b02ce32340b48caf03962f4c0158b6f02861e6c5c7804f00ee0394054825a8f3733a40b38c8d02d232bc0e584130406222a3ccc50109de4c32334cce10bce33a45e980030a020ccc19084ef07320e6c2b1857119b2113466e89eb07e616b43cc90fd0fea1f8c30e861919fa08fc36a86e119ea19a40e18b1c8cd30e6466c85810ac6065415886690d5e194c67c45e797a6000c280814909de052c2f3879b003a0e6466c8ce1089a10dc4838cfd0d723392483c39919b215c42c88cfd0c321b8467a8483121122b635b88ac8f371e6c67283210666059c11f85730bce000c2c8850109de241c986c44d0c39) (ReplayFast.packedGroup 6 0x2ef45f38bc19886118a5dec0810ca21e5c50382e3090e05a4280814909ee052c5de803917812ef60b492f717ae0fcc280814909ee052c5de8bc1a63a00725decbcb03ba00dc5e18bcb06420cbc16482b700fe28b2503c4870ca202040fb92528f2f121c32887970a0213dc23081690292052c462c39b00fa00723cbc65106660ca43cb930c91430e6c230481b97be089404a465198ee2ef419083331ac208fc45084870102000c194826b178223149818a0726122ffc01582251b0a33d43ae87610e7a449432889eb264119462cd803b10fe020c1db842f0e76303c01d865125ee166c204881b1155361660d824d1985206e2f5861b0c66191c1408473103636125ffcc89049a2ffa503c50109ee164491d916d097a118a462c329066609ac41a88a101022f04194833304d62ef41908d61047e121c0018501029213bc0a592f7089a4a24462801d256e4c24503822519220fcc64e4a0780fa281a95bc50109ee4ada97bc14902960e6401d801ca51322840408329066609ac5de83211ac208fc24380030a02052427b84ef02961134462801d25124c2495bd23b08cd4a2603f807d143d2f061998bbd0642358411f88a1090e02040018501029213dc277814b17b60e6c2338bc1003a00ec226923b24a7191c5f34bc1800613dc280848711420ca4199826b177a2f6c6b08bcb01022f3c0e28bc1049a119c190823f0aca220404188bf097a494a943c7070dd1494e28084ef089a2f5c91d83f317cd366e28083bd25f135862438501029213dc0a58167007200741cd846318ef035c24348c58736121c0408bdb1a0610dc06b839b196e0ccc194826b181e093446248a1890e05240a58bbd1a4e0e6c450816700720072450ccbb17be121c040833306420ca411f8095044a071406b826b18260934503807d11412ef61de84870a0213dc4ebc0d708c521fe0a4814b10fa21fc00e47a381ae09aa3cdc3bd2619179e15c8a08890f121c5cf87a31a4e01445de808117be1e6c63b850109ee118423185e7176a32ec1718d610386275c04a45e78f46121c6938b9f01021e6c63b800306660524190814b26560f8c4568d070fee08fa243c00301021e6c3d18c770a020ccc0a4832109ee052c243842f0bce2ef42308463247608fc3fb92891ac2366c21b8d03176a32ca6cdcbdb179e2ed62dd8bb4977b05240a5932f0fee4d1a5dac1e52309179e243842f01021e6c3d18c77000614041998149064213dc0a58b77086e2e543fb823f25fd121e00180810f361e8c63b85910a02052427b84ef0296179c5bb8b9b090e2e1c3fb844d172a00b41ee930d0bd618642318bbd0dc22ed42c583a90f2645bc7cf8b8b1ac307c417148b3818a0392243c321066605bc11f85e70102000c3cd87a318ee05242438b7f261a48ec8c8916c890f1e8c28084f708c20c84199816f047e2ddc040822500061e6c3d18c770b2205240a585eb0b7a48ec30d916d1b360e645f7841107622e9400e88b3090e2ef43708bb497df08042f248ad8b2222b22f3c00301021e6c3d18c770b220ccc0a483210296179c1f483f52656340c3fb823f17de34e4456c5eb115a186a5f7c50109ee189423045e781021e6c3d18c770bce2f6c0f280510292052c5f78bcb0fee4d1c5eb8d3d80ee1cd487e925307512fbe02880030b220204199832102de009411f80770e6a1ccc87e916f24da2f5c31f8bef0bd6186c6cd8f9f179d179e040879b0f4631dc001850106660c8427780210bce05bc0ed8d61047e34f42268d032476491468c4d3da56e179c190833302de08fc4a9839906420ccc0b7823f0102000c3cd87a318ee16440a4814b25ee00740b485730c364a1c0ed8021196e351402786e11d3a163469e52f786420ccc0b7823f07622542943c1db004201444eb45e781021e6c3d18c7700061404199832109ee13bc27e85e7047e477c0f28051004216449228077194a1ccc2f5923b22de4c922f3c02101021e6c3d18c770a020524277814b0fee11349438d0325ee070c0f88cb7009e01dc39a873321fa1e3c1d4919b0b16179a97bc1e512794a1e010808100a24bdc3d48739250d4bde028814b02921fdc01080810f361e8c63b81e500ee1cd487e92fb03e24bda97dc7a301ca140427b8f9f0dee154c23083a905c632ca97bcf9f0dee4ad465952b7a56e1ccc8b7878f0102089410f80030f361e8c63b859103ca4bdc97d9245260232942f5923b264b186c8b68d9b1f3e32226cdc399064213bc19784fd1b36463a980c21f0a02052427b84ef02961fdc22692ffa476118297dc225043e14040a484ef029632543fb844d247634e48ec8cb703e224f297bc0810f361e8c97b8c76a56f0204112821f0f361e8c63b92b725ef01440278cb7192a07c498a8043261d4ade0408021250f079403b4c7797ce2ea46a78d31250e0fa4280814909de052c63b8c9d0fee113420e89a298ef01441f4802118ed4a1e02883e9004205240a584371a221fdc64e8c7783b6275e9298e9c8f471e6c3d189d717524adc0a58149073605a400e8045189604b463b92870276359295bc0810f36275c5d487a31a22052c0a4839b02d2007400f8be71a9e358464e8043269135861fa93512651275e0a5814907361e8c0b4801d00060ccc190832f09fa16444eb85eb231e310c0f8823f0c3a186c8b683b1222a1a2c338865e9887))))) (q (q (q (ReplayFast.packedGroup 6 0x197c3708700989f16041d44bad8bd61bd25bacb7507de0fa46a74b759a6210046934a738efe1e82417c5b523b2068c12b8c068eff01cc04082d380d603920c8d10b0dbd02b600180ad01d3070c0c881bb01d221fc16981e502663192169c0e9038606440dd887f010201b416945578ce6197a169c1d303ca32ba0ddc03f0efd06460748191171e07645c3419183be079464640ad800629cc0dd80ad01d22f2a056c1bb038602b40218b750b2208e40c880ad183e00fc33c916d0c3d06ee16981c30376155c5d68c4f03be32920ddc5c3227e097c00a806d105e06ea627c0ad0012483c09f8d6c85a713dc31281c305a614042334bad83862eb407482d3189e2e0c036920f18ef140427b8466989f070c5d685c305a6140427b8c4f21f606ec12f846a989f03a40828329065e4c9c1774bad81d2070c5d68bcb008602b260fc04701592eb60748b7f0aae307a5bac0e903860c841978bcb059a08e46e74a73800603a45d68a7316ea2ea25d6c0e90aae070c0568043175a2dfc60fc13d17492eb60f5813f1ac9155e07481c306420cbc60f859d015a08e40218191059a1adc5d682d30aad2eb65d68ba903aa2e2a2abc501183e070c056800909ee155a60fc0e90386140427b8bcb05a6313c5ba8c1f1751313e0e180e917960b4c28084f714e6307e503840b08c52f2e5e58b87038e2e2a5f5c72325412f2e0ef81d3191129ce0f58a72975b07ac0e98cc296eb07840f58b8694e72ea40ef8c9c940f170c926477f8b3a08f40c9475b8b2248da38fc149029615c42b9801c81d3038c074814284a7017c3d0414381ba0202074c50109ee017c53940ad84724b1a049c03701f5000e6a98093000603745f5409380062fac3ad80410732024c60f80ad19422dd40a18bad004a012c3bf871f0fee331c07480770e6a1ccc12991230f1e35e48fe919b1b1a1aa46c947f78292052c0b4807100391d6e3ad877f81261e823adc0ad1942345427785010896024c60f800317d6052c3ad8bad07ea012c38f810f043e029c01e91a88eb70ccc190814b006a037c12080a68e3f070c04980ad1942140427b81db039233b466380710aaf44fc233410f8b1e00cc3ad9168815b000c5f58501029213bc0a58167007e02b4663810f0aae1fdc00e8d1508960e6c0538d35046e33b438f80d1175a009c5da471f80062fac0a5803f0a0205242ab8167263e00722abc5570a0213dc231800317d61c7c06a8cec8e3f017c5d680ad198e155c69a810f039e484c024807700464814627455780de01945038bac821f043c074cbad08020fd41ff8d851af234546b48c7b243a03a2087c10f07b6000c5f5803f00ca34d41f383dd1af234540fe8eed01464902087c00317d600fc0b3814902961fdc00e839b1a2a0f7469a40ad8a0213dc0568069021d03a60968c4e815b000c5f5803f02ce14040a484f7029600741cd84630127000c0698bea800703a45d680ad183e024c0018067140d0b4e12e8069227e2f2a001c0db000503a60568c1f012631da056c501012602b45d684f70152118c03280e3000502b60548501012613dc05680e90102043e038846281d302a428084f708ce02b40108093029203a408781c303da07d49478ca11af21cd42c190fd224605ec9238f93056234548978c4e821f44fc0368a06815b331c0e9809301d24a3c8c680ac81d31404277845107b610041fa8d791e563452056c0890096331c6ad8d89021e31ec0b280210a0213bc049845106520cbc94787350e6643f4891916f015a3e7c1268d3519da171c16c926905a6155c6bc871f01d2313c175877f194207ec4448a3d086e34523bfc50109de024c228924723fa34543bf80451f79043e66380210096043c6c2928f0e6a1ccc87e916f1f3e34d47da878f24d20b546b04fb58aa616bc2dc8d791b26199c203928b1a2936161f4840107fe34d46bc87951ad13586399916f0292051c7cf8d3500de04826adc2570b6a456a087c1d3198d02b60b292970f1e068c0cf80ad0aae043c0034d578a4a054263bc05f01b2000a621c3e91ab52f7e021931497af172c1ec4bcb8a0213dc5bb8460977b33846ab91d919752dde0388fb494e701942314a1f87d24912503c13318f521fe040887f017e2dea462c5910026005419784fd0b7a4c4a43fcb8f010221fc5cd807100de0ca4054833304d62e2c12688c517062e2c194832f05d6073416c8a1c918b21fc5cd81c3171e02040388b8b00de2ddc0448049049a2e0c16c928490ff02a46cd482f8bd60ca41978591231e1a34177481b8066163c5e58f2e8f2f16bc7cb465180aa48fa243ca1f050a29ca040c487000619443cb88c50102353c0fb8bbc8103121c3288169010205240a58a07103600e400e81e7105d206e46280810ca2281c243816925ee341c28084ef089a0ccc190823f103602540ee887f141e01fc5e0ca0d07462842503c4870ca205a497b80030f2e17ac28084ef089a0ccc0a48321029607bc11f807d003a158c30e48c5890e19440b492f7010205240a58a071782070c0fb81ef118a191c6888c9d1a6210dc01682250b1e45a41ee8bcba1ea0ea25e0c0810c8e000c328850109de121c0b492f7089a1e5c5de82e30102281c19981490642052c68884370f420e6c00e8039047e32741128952977b0b8c28084f71781281e32887970006140427b8a0705c6) (ReplayFast.packedGroup 6 0x349c037813318e10b4e040807305a60204024877f026a008c056800317b6008403b87330f1e2dd42de87a100d2019c65b8c6d1a8a20bc9148d4096eb18fc69c490983e206ea3bfc77f077a2f9a3cdc01523311dfe04083bd0046000c3cd82e1802600542c885eb0b7a15e417084fd89ee0ca419784fd0d121c04359865e85c3140427b877f0c6504d601180ad000604d466e82e112122f4c6788bfb01022dd45d64bd38006242409a8cdd05c202b489e4909804224245e94bfb826a2f9e28084f71787034c2314bada44233e25bac5bd19fa20be28084f7175a1dfe066846285c30fa46704135826a0b8467283ff19c10b8609a83db05c201ac603839b04d21fdc657804f004602b400188c519e220bc12b8769238a1dfc8f28bd28eff497c9888cd8894b08f4100413585c201ac603839b04d21fdc657804f004602b4001813519ca102c4628cf122ae20bc5e9876d1212129209ac2e100de04d2170c39b04d21fdc01180030292052c040801d24be336498882e10efd04d609a8c648fbb10bc5ba477f99ca19a499d42e1995e0ca419791370f2a102c67c82f518ca0b8446d42bd8b820024040833306521f7422f826a84d30024040803d265a0024040803d015a0af4134877f261e04e40048081007a007c89e8c5294e7034c04042698006008c53985c309ee140400480810fba09a415e846294e729cc15e80090102000c01180ad06660ca45e185bd0fba2f3e062826a978700240408041196632dc1f1801f227a332a539c0090102010415e8bc3268a066401f80030046164403980ad14e6106c2de8bee9787013c15e80090102007c0018023015a1dfc53985bd0fba092c5e18bc71a8216e48a04bc78b76453a5e1c6b1004529ce00f804f00ee1ccc3c7916f23b23e7c69c49078b7a4cda3bfc0090102010422ac45507c60fd469344559a060fa468342bd8012020401180030a0213dc2e0877f057a102c99b8454857b013c2e0803f007a010400f8009000602b481882bd120e30bc03b810f0e6a1ccc10f90fd0f1e49b48ec842f2476314a483c0412062013c01f801f015a000c03b87350e6643f43c791d9120e3a5c1d48c991ada10bc087821f2475241e01f80ad0006154c2c781a3194a092c3eec00d001e164419084ef0bd615e43198ca10c32029430d477f82721dfa3e3c58f1ee11dfe011800901021dfc001803d188e1704004850109ee102c99b8c1708cd1dfe0118009010200f49a9445581a6119a15ecc3b02764ccc686402380e6000c01182bd07b6437c9a082bd0046000c1ed90df1a220fd46a742bd815a0af44838cc30f8e34c422a85bb0efd115615e89071986013c011807300061f7422a8c9c8f8f0af44838cc3009e008c67487c71a22009c0568003029629cc004806b0fba306c03b8c9d0e6a1ccc11e90fd0f1e029c750842f256929ce1cd82bd004605240a58a73193a2ed60b3803f003929ce0118907057a330c056804f0f8e344401380770e6a448c87e858f0fba0eac0bd803d01ee312a483c2bd004629cc1cd89070fed29ce3e38d11004e02b4001814b1a6201445398c9d047a00fc053842f1a7929ce02887dd120f00f49a447dd8f8e34442c78027015a052c03b810f0e6a087c87e8fa68f8f000c39bc59b00823e8a15ec02300e602b4001814b0f8e0af400f8027004a29cc053823d0e6d0af648387c7057a2ed465d804f19c202b422f8c13262e1f725dac7c717f63382483c023057a0e6c3fb803d25fa1f1e3238023176a1f1c020803f007a02b46468cd9120e30dc0698c07009601dc39a90fd22462f3c1d547c780462ed43e382bd07361fdc0568be700061cd487e8647178d1f1e15e839b0fee2ed401180ad0296029c10f8bc30f8e1d848e98be780ee013c02580d318052f0e001814b014e08f43238c8c976b0af41cd802300e6000c00f8027004a1fdc7e0845519210af6011930d17860af400f8027004a191c001814b14e6029c11e8eef19210af615e8bb51a4d0af615e80ad17ce1cd403b80510096034c6074be7815a000c28084f709de13f40a590fd224630fc5f39167085e029c10f823d0f8e2ed48ef4c3f9f82000a5f3c0ad26710af600185eb013e028401f803d008202b415e873500ee014498742bd815a000c8918be7187632442c1817b0c3a0af42cc8d1c97cf448c87e80ad0b020eac5da8c3f192a2f3e07b817a978702b4001814b19ba014448480770e6a474c87e91230fca2f0c5e380a7120e46e25e3c42f089233848b38cd8978702b4001821f047a1f1c6464909829624225dac0ad26152dd610f80a694e711246834909803e009c0128cd9191a112411e80a68eff007c8c24455841206ea011c0ad01021dfc539806900462dd422a8bcf196e49146654455815a0204539806900461dfc5ba890900ce2f1c2d78081009202b403b87330f1e11545da824f230a33725dac08100ce04cc63f4909810201246748be7198635f40108c608047020453980690efe310c0118ce91a622f9c66180bd80422ed2011c77f14e6310c0408049001202b405e876d23a601dc01080230cd22f0a05ec0ad0efe29cc62180bd0b5a4614010890917a502f6056877f14e602f4001808100ce01a465b8c6d23ba35042e28bad1a8902f605e80809887310c6a783ef1a4d2f1e0108bc6994331ec5d6810298f713dc194832f09fa)) (q (ReplayFast.packedGroup 6 0x349e1a7818d1a3b19ec1654d198c4a02a47234d158d263382688c603041e08b2686c67b059d341e2998702819b033490840cb82920a9c86d40c78196031a681c06d037933f61a7832d057e08fa3f4c1c10fd201a43ee4cf98bc63bb2678c4d709751c7e1d387e900da0562334c5c902d219a42bc82150672091c01e871e99db18546484ce986f23386299870099bb0cb418f833319853366196831f0595031e063801c99ab143c36f4ccf8552197a5f5cbeb1805332e16582cd0086064a553c603154d331e28889b08d4310ac2fa469d854e0072214c6a10d39087621384290439330e8758e9906710d661ae835913dd32ee086849e840b05fc1024c7785520ce2168cc7705a132de19c90eb042a15e2450c39d1141196e32d8578996714dc1bf8704995f143c30186de8d3b1a742bc4ca58d261f7a650c3770671327601f8e4e99330444291814e992b18049624c91875e1692646c5790d2e06d41764c7f854a311a63bc32d048d1a5e34686970af1069615281a498e314b423344bb879612ea0edc1db1d3931b61ee918298d31b2c8a24b7f8a522dfa1d5c3e10755094e2dd825298cb163c793474587ce1d12630c3e724150af61fb82bc8e870f843a14c5386d248625cdc4251735231e28d88c6989715fc12d425583aa0952623c34f2151310e0339290987f00ac9234c3b80aa3a825e3c525178d2ee61b28bb8986f14a49324c2f8a522e1a456c35111591a3e299868e9837144c9284c17806649b2503c1f5140d304e02e8f9a981f0a4c8594c0b8a1e4952444c5c11111301e1fc922a980700c46ca4bff80c246ba5fdc045253d2fce0e89260976314d45d847f787361fda5f7c0471cad2f9e038911497cb011c7d54be386d6433c8658525178e053c340810509712f6e28484710a812f4e292880b102e433c865872f02a24b341289130978f0dac3774bbd835246c25dcc5211f892ed629583790e012ec61bd80cf02b112b62e584ad07b12eb628e853e97374aa4226408b854e022a5c7cbe517c6140a5c5c11d1dd12e1e2898550970745340a74b7f88ce13ac2a84b7b8a46042c0a74b758a3e1b2c2a091450f9a1894867915101520542484c4250a2e185c22849078a7e450c37748c789864382462c3751bd91fae1af862705021faa45fc53706fe1c02456c6790dcd022e13682710116420243fc34f1ff20b2a347c62d0d1e1bf2417c6170dd5202631485788e631cc40a847f38d1e495a3eec37f2529110622084450a0519a62cc8798875716b42c091b9004e1f8c3f090fd22de0eac2628b6e894b448c3f944558b2a12f215ec1d504f109a6030912a84a7041c9008c96834705240a58bb4825701bc095402385b20922001c0030a020ccc0a484f70652052c01184a504a621fc5c78ba504d22dec5cf84550fba2e6c1cd925f172a0fc44048b8b04d6093415e8669117e068c00e46698046129412987dd1736115443f800324be0ca41348333101209ac5c78b7b1716093415e8669172a0e6c5d2814902962dfc24288c7079e007215ec50109ee0af42334809894a008c1298ba5173e115443f80030fba2e6c92f8b9507e20e6c05687f7121200f45c38e9f16fd1f761348d9a88ab094c011845484d3008c12982688eff1dfc6968d2707e2340a3bfc77f1a1a0f94683477f87be0f746a544a5894a094e1298065028513f60518618894b008c12984a50816115622a8ba8894b008c5c7887f000612945d484fd170e08f44568bf289fb008c43f80d30046000c12984a517522e3c43f850109ee2dec27e88ad08cd13f63ca8b8300a6000c86f8b950066163c1cd80ad043e027c8b487f70eb22e2c3c78ea123b216e45d88bb9118a44da252c02310fe000c86f9341004621fc1298003094a2ea4069850109ee13f4483846689fb2dec5c7839b0a020ccc0a484f70652052c3fb8b8b04d6093445f801d118a119a252c02308ab2e7c3238b8e84a7094c0118be710fd094e129814285c301745e342d380ba2022134c0d310fd04d606e8200821f00cc2c791688047000c0878135004601cc169806901ca0f6c13442d387b60204134d0df08a9008e0018023021e04d499583db0b2201cc13485bd05c222b42f284a5010109a6986813584d2008c0018501066613dc194839b0fee04d4040806b04d6068e27e8466826b034c08783db0006437c1cd82690fee008c2e0833309ee0ca41358c770bd613f431990310d7244dc380410f821e2f9c169410f85a6034c1cd82690fee043c027804b1805043e194839b04d21fdc199826b026a052c0a481a3003a0b4c011800324be02b40878c0b196609343ee88be821f059c011800324be0e6c13487f7026a02b401380770e6a1ccc87e878f0efe043c217926d07522ffc6cb410f815a09a41cd87f70046000c0b38329066609ac2e081350b2201cc0a580a7043e2fbc0878bff0fbb178c440477f829632243bf87dd021d068e16980230006497c1cd82690fee04d405683330652052c024806f00d609ac27e9303105e08f4053842f175a009c03b87350e6643f43c783a916ea154c35981a319a92eb60998c6896eb009c1d485530b16068c66744fd802617041cd85910bd618cc27e8578905f20bc31f8d07177a009c98b482f8296329468c8025021e01dc10f8735014e43f4937477f991232cc012930724d90b4e3bf808105a6) (q (ReplayFast.packedGroup 6 0x2afe6fe81391df11ffe3d685428d1f432c8678211051e0dd4698460b86fe1ffa117cabf045d02be3478533015e182c8a44a0586be0d7450240af815e4c3c18d87009667495c40f4b2d9f862cb2547c97f151e0c1c4a14b2d82e20a147c74abfa6021dc2547cded221214cc14e815b12fe0dcc1c7834b069a4afc409827326962afc1b382fb16662a3c596827d26561d3c5bd534ba69627ba876cc5321da32526f6cded12fe0bec4c74abf85f62afa6f6c29d0f960db418f834d0696056c6f6932d83522f3a6f6cded12fd453e87686de9bdb37b44ac827d12d937b695f914f1256271c4ac896d0a4a0dac3138c53103a207c410932d26661de43aa82a116f637b2577c17115dd20662c88818a03706a41dc88c49fa7406c16d8fd2a6970bec4f2465ba1c6196c28153498c2619dc373534785720adc77f47ff828e1b3c87587fea57f051449552b7856e3e3a3c2c375256d08861a1822105720acc3c24fc39f864afc37340ff806e03fa9a2c69902454d061a6836d26214cee12b8fdca67304745d847db82ca1f6c0d0533786821b7a99ac68b08f212d28bbc5cb22ed2cd61b1836b16694cce10783430e3103fe00880fe891b2dec28680f7091a1d3a998c1f70d854cbe8698c949a8b0dd40d4836b0a4a2ef46a282eca65b180c1a390d32656138627086dea657083c1a386c90ee61c641598d10954f1804553482f86a620ba994c3530ce21ba2993c35306714c962ce86188e0b14cc2bc84290c5a1c12990c3730e1e0e3a74cc28b03520dd474c531f851606a41ba87eea63b11f432f52f186f6033c9785315a19e432c69853138796108297cc34519290c5e0b3816904050a8618b82a125f14c46389838ea1ef433c8658d57259a02a487b530f8fe6184628b8610a343109412f8466a1ef189413a4223844646826bec36f21ed184630886770dc91bae1bc8d7c815f145c37586e90c161844057530d8b8215e2984c31d05dd4c0e3838e56a603432c62952fb8bc6082296cc37503520a4497d875510422f1c96686810c4a4b6297dc29106d614946ab814f0152041497d88c4a5ff0de434992fd8e1e1c02864c36d0e1e1a4c8644d1586f2345297dc32d177933861bc86930e1e338297cc2ed0332096297bc70f22111e163c288170db54b1611f859d25894b260d9826aa58f0aac19c52c58072065295bd0cf219634f41968d30a56b03dc4dc52a98b2e090a698c36b1a6132661b18c989cb3011c72c466f807e00f4164466b8cde155433552a18b0605ea94fd15f24a919f61a8800f0cfa4a5616680430595364e292836b029d355e1b58d56962f34f43c44a4b9b262c5c1808a4aa52307546fb528b8a6e033c944c4250c62119a943c5970b260b3a942c3cb1b2b14b46ca52758c4a02a4137526f823249d2936c5990c35498610b92c8a4bf06cc93a806704dd495e396864a8fe31fc436d5255859248040c952538b3a186a923c2a50cf619cc646522d8da648b2922c62b0c5e15e2920d0cb222a1b2c1b18145219e432c6ab82df01521df41068270a47f0464089801ca46f01b4135522b859a48a616592218086457a16fc3650a4a2f1c16f814e98ef1b4463b521d84e209ac2e4924aa4330d4433c9286a4271f7425984648fff145c375860b0ffd484623d8502a4170cfc1c2509d88ce1194215909c9b370ddc6cd47e98cc21fa269ec52506d6433c8658d3c90270de440952018592168416651dd8d0212fa8d8c37705d946a603781269d2f0ddc74b4ca1854a32825c1c523098a2e0a18cc7550631332e165859d1995469607780faa33320843aa8b7aa31b167440c516d86be0e128adc53102b1455e34982eea29f1b2c3648b6ca1b343641c2514d8e16446c960514583c23f5a8a0c36706d228126edcddb03c237ca89bc2110516090288dc6292235358602f806304d51ffe36688bf0ffe14dc2e28d609f973f2c1c74f71869e062c7b8401b803603ea894c5c90c65446e316867c9a8b1a040828d44a22b1894966510b8cc20b2a870c5c30415433623c868b0ce6333a5c1c477170542ce31882749a830dac2928d41259942a61f08e149d330dac74c5081854a0baa818d0cb17713fe67e081e717553f1627384eb08d53f065c881eb19d53ef665881d317213ed61e5852d08c13eae196823e901303ec16441bd8b9a01a40de47038a661a3c40487028223148c1b58bb90222350215fc2bf067112363d9848c9f4f37dc0ef8f7c9f473d9c0998e2c9f370a9434982ec9b13362403081269ee300d411f4e99842209ac3f780a90c4a3a646ab4f39831a21fa37fd0bd25aa1bfa793c06324953bbe8668c529dd30f6c2ec4ea1a2be2ec274ec20b0406018c8d24e99a19a4b3274bc1192251395e34988be9c9f0dec86d4ded8d322daa6e7c4c521c1366e34c811d05dd365e29291589b2b47dc25b4d6d854a349c3cf86d11ad9364e18482ff148136363af866c8e3f14dc1bf871e9b130a9c07582c89b0b0d0436e4d7d8d461c126bcc33f12b135b6152879f06ea1b4c64641298e0e1a4c09486e88d4319ec0c382ce8433086435045f5885618a42fa4d698796106a6b0d0e302051fa60b782ca8e3f1fa438f8cb29ab70c9c1234d5387961192045c325065a022a6a2cbc71a8343340a74d3d978e3ce40a74d3982da1a7269ac2fd11c134c6966911b1aad34b636982150671) (ReplayFast.packedGroup 6 0x177c2cb85910bc202d45888ae90d0224ea59ecafb145a2bdc144854492771514144893a95d32cf45744b6786d646645e34b3d860e291a588cb67167a2c441808a46967b291c34c82a5167a349c1658a91142a180c8559083278a125c74d8f6c96cf2d9c17f83090d0228ec34c869314a2151452b4b6784ee0a1c144887f141915161af85210a8a45b25afc3dd21212c2e28e914924e52a6e15c8f9c942b0c6c18e866717ce0baa05ac5950b22165c2ef86a90d621ab405a8a1515352ac628f854122862f1a54dd3b9135242849dc8b671536057c5588aab26e20a141838a8695634f04558847308de2d7a558c09503be387254dc15f21424ee40718a9b15562ac4239909095632ac45858b5f02e24e8e237809496cf4ee40af84d1099e2d9a553caa71c253f167e290bf838e379a7e2cfa71c262f9c1ef8e1a89e313c42a84cbb997642fa555c34926fe0e3a54fc1e503be3e2254dc0dd089d285635685970b2202d450a93bb0d5a165c2c880b5142a4e8c71c8a9b1f8a4f1254ed1250759285635686b11536177c2cb85910b2a285430193bd23fe2aac54e8a9e955713442678aaa954f077c7ce4a9b942a16442cb85df0d5a4f0c0af86030c022a9c85084d115352a9e55390a185363f2a406c09520a242849e38033090620341d653c7812a0ae485053c3816a16442cb86ad27854f167e681c71ff54f0e9d18e3901c64eee81981d91f994e8e0ef8fcca6932f9c971c69921f5285605a85e10b2e1ac43568a152407480c7df4fc58bc216fc031924b0d3236442ca85911ca64abc06f8fc525c5480e0ef8e2c942b3efc0e381d91fea409403182951d4502d62f085950b22165c2ef86a90d621ab405a9349185e28527e5c34b1f95285635686b10d52177c2cb85910b2a178405a93490af6480c9dd8603274628549dec0a30536090a901c42f20b642bc9de905b0cca12247df842f006605ec3b091252406305a9e0c0e1089d480e78e93bf1c5a00dc9018084a77f0f8c099907d0cce3d9a9decfbf215e00cc8fe90f5a1ea0eb29a4c15f269218048558601277742fc7e690670ec60f7c8418667026e3db29a4ca4d14ba13448558fbf215e180c15c8a0f145e0a6c43f4cbba156120c833453d8996416a05ac6a90b221ab42f085950b2e177c35880b502be4ee452a8a6b09a24ee452f853d14a927563028a168a7b11bc04a9089211a411c30282b90746043c172c75f0cd502d62f085df0d52164435693b90b2e1ac49de8a65277229ac2838a55277611cc34080b514de0dcc3498273148629a428d84770a7a1f343db8cba816b1a0448393491f7e42bc1b58365144e0ae44ea8a43146a2ec417280b4a77b1ab43588c2ea3ff144c8ff8550a777132c5324fa99f520f7c7ce53b9869a1b9a9dbc10906c637829dac2872415022e154924501154ece1a082870c06435490552d18e264b429c1c67927054ec6326872d0fa102be38380ae8fff1ffc3c653af8bb610629d6c70b10091ed660586650f694eae0349162a70f4e1c232534986d2241a98ec3532691331e2858cc6a4c3032493042af855e4c7210cc62b04310c8619980030bee0c8412243c580ba0f125bac36b16e91dd613f8774a2f30d048bc52e58a4a4b92720c1051c8102de03380b6a413177490441918a160642408c06f10212cee26884cd16753ce62c98f38a753141c85c4bd386b62f4a85cc51d217214fa9d3c4a927154e9629a80c324c94e8e26884cd149d4e8670483f31c4d4e7e0699250a73b0b2c9cdd2710591378e0f381e503b2378a9ccc791129d4e5e2e586a49403147428f851b14014e5627a8462a7270d745bd539180da46ba9c7c4f509fe119a9c6c52d096d4e2e03783d88e9b1d342a053898b9e15e2686c8011a1a0eea9c3cc7107b14dd69b98e0926ea389a9c2c55d07b14e0e1a886eca293452441050b9a1721f329c0c51d24e54dfe192831b05954dde0b393769ff30d7c6344fc19ff23f029bec4f509fe11829bdc3fb208d32860a38ca0a6f303ec16742d1a50608dc22740a5814a0b442274ff983ca3fe26f9c6b5059937a66f98de8a6e74dcc82983e320f14dde0b58240a6eb0f8470b537387de0fec81d53719bfa077c7c2516d868245b29b7c59d0c414db6941844ea6d71e444b75369844e089473d536787f21d8a9b2c1331e7d4d8e3b283b31f06167c167536182663d6a9afc5930b2e0b2a9aec4cd13794d6e1af8fc296c713342638b6296d313345b453598a12141c4d642d1808e0b4286cc4e721b1241e28e89069be7079c0f281cd1be5495607d9254a6af0d9c6f0535582ce05a410352e782ce4b9a9a9c0a100394d46152837905d53a162ce8e84a68715749a1534f86ba0e1265bc34f196d4d36285850713754d2e2bc932b80320482973c16904013f5e836908707de38727bcc59b07653cce19f834112b51d363a6814e9bc3147c973814e9bb71b3c1528f3283c7078c0f581d51bb5078e0f181c703be376a0f1cf7903a6378a0e4c1c91bc2072c0f18df09bc337840eb8f7683933ee471381c91fe50b461a78041008a0b426f4d32b1fae07ac6f4532b83a607546ff530f87b215a423f530180ce01a484052e98a16361292bc50b0a122d1234ed0eb0d3a0ce28a4c7ad0a81436627584609f870d0486c8d849ccb39941158f849bdb142c284850716b134c628f835d25d1)))) (q (q (ReplayFast.packedGroup 6 0x15e46c182ed0b8e0b6c1368d7f049e2ae2578c6d30da2059c57e839b168a168c2bc85c715e12d161cd86d30da2059c5a285790b4e171c5a4863d1a352d262c085d8968b16742d08b190b5e190c6644b198c862c746c74afd95e22bf458c824b16220b843238d28968716b42d78cb896331b4c3678b19167b17143194b1996322cf43238d5e967b0b6c54e85812436341258cccb9154e32d257ec6d30da2059c1cc85a30af2169c2e28afd1623191c65e4afd95fa191c6af92671a512bf658e8afd1603191c6a64afda3c62bce3238d5c95e318f43238d5895df34cc68983e317552bae2dd81c518761f640874ae9844e3952564c4710c020642553c58107c246e2336c4830b1619b254fc4950b6e1a1a54ec5af0bb12a6e15d8bea950b189c6344a7f868e180c0c8493b8a3e064217ec2fd0b7e17923a0c3510a2a4af239fc37325f9094e0e382528cc7018494945b38d5a1ac439f83db0b66199c17245b38d5a1ac4354893b0e7e16cc33190908b67070c1ed8a7f05ca07f40ff81f70cce1d042d9905b215e3efc8128f6700660b6402c91fd0eb21e3c8ec819f215a093422f8ecc8b670fc42d947419fce0fc47fa473f87b605cc35886ad0e7e1d045424a99865e0ca4175473f87b605cc35886ad08aa2a622a9c02b044a1cec54d873f0aa61d8471b4a9b98761cec39e87689533476c5404a85950a2a6483e83e921212a661f683ff20ed2a167168e2507ca386a540ca811c5a04f46e34a81827e04e478e493b82e616fc1ed85e485cb0b9449d4a7f94fe384c71683f11c4929fe53f83ff07f2414253fd05b07ea42421e4c1371bb10b961e483bd07ca0b9249dd04520fa0fc4172480d913234d4479475f838e3f72391c23717dd1b9602781cf00ed132e2dd919482e705cc26582fd0b2a1ab417283f107ca4112172d05107be41da0b9c4cb02fa05cc17e85e10b2a16442ef85bf0d621ab43338d910d323c9c17283f10cc704dc7b042e59ea23f9c16c905108e611bc52091ff147902d626582fd0b2a164435680b505ca419c1ef908285cb02d4265817305fa16542cb857b0d521ab47d4866307be00cc84291fd05ca120c3b086011539198e82283e520a102d626585950bbe1ab405a86670b6704dc7a840b5899605cc17e85970af61aa435683f1016a1d6404a8033278e05ea05ac2fd09960fc43c785bf0bc205f46c886991e4e177c33384cb02e602d435685b3026e3d0a2d9c6671fe23d8402c82d914720a040cf44cb8b221ac435684cb212242ac29ec6452049132e071817c87932d7c82d417d8b2a1ac4356817d20b61ab4358817d1c5a1ab435885df05fa4efc0bec17305fa16542c885970af61aa4356817d027e0f2471d8de705cb00cc24182b905ca47f21e4c6ad0b2a04fc70943ad8ebe05ea0bec17d1c720fe4833417d827e180c3008de71c76384c241810f006643d20b9c2fd0bc216542cb85df0b7e1ac43568173154e480c1fc83df1f8a379c34c81c71f4e386c038924a82e71ab435886a90b2216540b983c920b60e442f085970af616fc7df90af2156058c0ec81c700660ae430085f90c0640947fa817d255e3c9c3ac8761215a1a648928d91075a41f433185b30e350f260b985e10b2a165c2bd86a90b7e1ab426586030a7a41ac7ce8a9b03b2071c8048fe71ca6037c9578e9b1e4e3aec73890691ea21a64029802b1b2205f48228759092e16cc8b783c88a7b05cc26586030c020bf42ca85970af61aa435683f11019132e17e85e10b2a16442cb85bf0d5a419c9e283df00c6492c84186991b2105ce0b9830909960bf405a85970d621ab4901830109922d2434c8b1882e7038c18484cb05fa02d42c8859702e60a140ec8a990486028c9d18b4482e70c2426580b50b22165c3548173153221fc1838af082e7165c2ca82fd0d5a1ac405a84cb0612409439181730dca2bc40b882f91efe2c641ef86991b223e020b9c5950b2e1aa46ee853d02e51c8e0ef83f91efd1b96354859726fe3364167830909960bf405a85e10b2a177c01b808500be0194030806304d642045648b1903363f441ef8fce8cd700cc0be417385fa17842ca85910b2e15ec35486b10d5a05cc8109007153e0f7c0e38e01201e3f649718d9082e705cc0b886050cd640241f890248cd7406480083ad0e4619aa29ecdf90906380a265c2fd016a16542c885970d521ac435688ad263a18443728515127614f453f84cb06062c0423783a30c0a412a265c4730996424253fc30315fa11bc302909e8a7b14f41818a808a7b14f41818a7e8a7b0e8c181853d150924ee49d8a7b152a2a5c54984cb0746415c15c8f949277266449d860515d62d0c0b884cb1f7d24ee49d83a315d62d0c0b884cb1f7524ee82a8f9909962bba17ec0b50bbe265417e85e10b2a16442ef86a90d621ab45748a55263a18445278a0d12762932574c6ad0d621aa42ef85910b2a178417e830315d222b41848a5495d32be498e861115ea29f4579893b8c0a32ea17ec0b50bc216442cb85df0d521ac43568b1115d224ec59e8a2d05fa2b7a59ec93b0d5a1ac435485df0b2e16442f080b516222ba418182f7147524ee35686b10d52177c2cb85910bc202d45888ae90d021a643498b3d12760c0c52b493b8d021ab435485df0b2e16442f086b1016a2c4457486990d262cf449d830314a124ee35686b10d52) (q (ReplayFast.packedGroup 6 0x240c48285b58d0a334c16c8c8484d309a45d38d2f07c6343a134c269172e0fb4682426987be0fe45ce41658da61b4427a86cf0b7e1a942bc86b125e90016002826902ca16d442385cb0b0a2bc2423c5b5108e34bc1fe8d28908f0fac3edc3e71a9916d61ed8fb7250617a41f085b482cb09a400283db02ca4a0c3e441658fb600141ed84f509f601940b284b924ba035c9c741658fb609a400281f903de070c032839b00720cd427f833109f6059c06e80d70122007407380f513ae05946908cb519b62f6460685ab1f2d05961c883f318e632f45f08c1500b23bac0b2802d0112211a4ebc5a317f51f6e00283db03de0cac19880610fb6199c17689d709522d1492e938e93af001413489d715e32bc468783f31a992bc61fb83fd1a11275e59e87db84d200143b787c98f920f9c1f98d048f9334a41f08d088edf0f6c94147698ed20f841f58d0e8ed334bc1fb8d048bd31abc6a445b58d5e3492134c269074b13fc27a89d684d307e40fe8ceb03de331413483a501ae331463c82d906620cac175833504d64e3c1cd86d30da213b40b385c70b0a15e46a88d130b3a3dec6bd8435157509a60fe81ef198a09a43b491c50b6a035c60e805501ba47945f445b583f207f467581ef198a0e9612783a484d307f40f78cc5000a0f6c3338d8305b616e40fc8ceb038630ec0d08c1d049e117c6bf400583fa001413485b51a6509a600281fd04d207bc3928cc48b6b00140fe81c304d21e3c0f78cc503f233ac2f48c790da21b3c2da8c1d049a015461d819f2336169c16a8beb1b0516d60fe81ef03f20014675839b038609a43c78cc50da613fc19b84f509da059c22f8d7f0b6a093c0d0876f05b645dc6c1476f9afe33ac2ce86391af517a602c87c905b24764699819f074b1f6c6bf400584d245bc3c781f903de070c19583310bd22bc43f190fd000a0bac3b785af17e62bf464b86d109ea1b3c27d8bfd18ea2c4464283a518de12dc02e86a523b2171464043a58da613fc19b84f509da059c1cd85cb22ee16142ce85a118d631f464183a518e52c4663a82db24ce2d2257ecbf30b5e2bf45fe8b11190a0b6c7d98b49834231bc127845f19012c467db8f9f18dd2bf62d78c968edf07bc002826922de318c3b78b431972016c37b476f800a07bc631833106560bac0e181f904d217a4924833515fa172c2e38cd304da333416e876f081a2ae41288b1095fb2d24032839b0da61b440b385790b42334457e8cd305ba194c343849309320f642068cc0969316ac6698afd9f6e1dbe09b8cc0800b070c0f781f904d217a457887e321fa00142d385af16922d0a002c1c303de07e413485e90f1e1b4436780050ede2fcc93482d515fa2d7c604c5cb17d712cc3524b5fa2de070c3c791d924d20b545f984ff0da213d427686cf09f62d7c35285c501ae308a5afc493078e035c6084afd838609a43c7919b01ae309a3b7c00503de09a48b7876f0dee32e23b7c1ef038607e413485e915e21f8c87e832b06622bf41768b490b8e13fc27a876f08cd2d260f7839b00721b4c36881670b0a15e465a85a1030e334460191a718692bf61cd86d309fe0cdc27a84ed02ce172c7db91770b0a33042ce85a1196a32f466483a519a100160028afd0106199a57ec1c303de07e413485e90f1e2d2406b8afc969307bc65c80571623035c6024005838607bc0fc82690bd21e3c00280d715fa32e402b8c0495fb2fcc02e8c10800b035c00281c303de07e413485e90f1e2c445f982db184d00161cd8331065607bc17681c303f209a42f4878f0da60cd4368816715fa09ac5a48b5f17e6093c61285c70b0a15e4606859d000a308421a8c1496bf0e6c36986d102ce30141288ccd0b8e16142bc8cb50b3a0014664843519792d260418ab895fb0cc419581ef05da2d141cd81fd0da61b440b386c10b4215e43b7c3d3239517a63c7832b066232c42d78eeb18ce17a43f190fd15fa0bb467d82db23363ecc02a8cdf18121dbc5a2c4a923951dbe673876f19b62cf62d184bc8edf000401c876f23d630e467b82c7234d2bf62f487e321fa45bc36984ff066e13d4276816715fa339c7cf8cdf0736172c8bb85850b3a168466d8ce319de0e9467b4afda2de3edc7cf8cde8bd316bc0b385e884d307e40f781fd0386059c3f0826919d632c42d785e9963a33dc2f48cfb15fa1aac6734afd8b5e2c7467b86d304aa336c32b85c519e618ec67145e98b5e2c7467b85d90b02336c2c291e319ce338c933863b19be171c67942698fc21e4c0f781fd03862bc466282691a66485c0fe81ef03861f845788cc50f2609a469982e103fa360c0f78cc50da61b3c125824f167a35fa2c2c6d30da2059c1cc85a30af10e962c28483086a0e92134c1fd03de07e436984ff066e13d4276816707362bf468982691b0645dc7db857b0b3a16846b38d7b1b02120c1d284351aa109a60fe81ef03f22bf46898391073633140e186d30da20cac19881670d0216e416d82ed168a15e42bd859d0b4235ec6c08c030ca631342f48d7f04d21f6e126845f183909a666282db0b7201940e181a10ed61f14343849324ba09a42068c79026e359a2f4c24f0bd21f6a5a2ccc505b60cd419585c704da35fc1278ab907a2103455e8d67093204f463c826918992bf61cd8cc50da60cd427f86d1066e13d419584ed0662059c2d1840922ee) (ReplayFast.packedGroup 6 0x70c2be86ad1a9115f665c804f1a864c5c91e43c589ea0cac367833109f60f141f1857d05da203c2f1890511ba0b6c3428cd712061ae425a480f99a633ec0e183350656178c170826d1b3e093c460457d878a0f8c35686a90d62178c47f8d77090636921e2c3c51a421ab469243c5996a070c91e876d0f4e3ec468786b91a490b4e124800502ce2eac2cb85dd0b0a2e5c16382d317761ab45df42d3973a2e340e182db24362e741ee8ba0858f1b4c368839b261909260b280050ba608241698249171a2e5c1638b9d078a01545be8b4308be2eca1e2c005058e2e742d781c30da21b3c1e287e10f1e466c9348bbb05aa30221e2c005058e2e7403785810b5e070c12a8ba709520f145dd880f07b62d0c92e8bb2878b3ba433342c78b0216bc00281c300ba0f844078bbb058e2c745db86a7177d0b1e1f0805d2305092616980050ba608240e1824900a21d0c1f785ad078a0fbc028918284930b4c00285d3041205940e18167058e32d40278249247a1e3c3f0857d0edf1004684457d8b5e0f168fc8b311a2d092668286d10d9e34842be84b30b96199c2bd86a507b60b5412442c7800a174c10481c30b020fec16390fd0fc62a745988cc90c8232f2163c1c302ca0b1c1e283fb15fa1dbc5af8cd1180630d25afc3fb0b021b44367804f04920b5409c8725188212ac9cb4afda44205921e2c3fb0b020cac19886810b560bb42ec87e30fc243f43c7923d197233440378c071806330461a84a922550b1e1fd858103861b4436685a115fa16ac2ec87e10f1e48f433f82c707892bf62d086d309fe1b4419b84f509da1b340b38afd073645dc3b782c70cfd2bf66a1813f0d5634ba3b7c13918b115f636984ff066e13d42768d211a0a0e6c8bb43c5827230d2169c76f16be0b4c5c281650e4a03ac0e18afd0afa0f142bf8beb827e35c21e2c3ef153a1f9409f91d3078a4a3c0338c188afb00142e9820917d61614366857d0afe2fd46c7823708924d0a5f5c1c30ede2d7c1698afd07de38f454e4b858b461b44366867f058e1c9609f813918910b4e3b78b5f07de01440e182d30e4a334435a8cd68e4b16142d391c285a72d7c3b7858502ca2e142e286ab0b0a169c0e182d307de2fcc09c8c5685a70fbc2c285a701d61c946ac8d5d05a615fc60a806707891c961f787250fc22c7431d8d9c970b1dbc5af83ef0b0a169c0e18b8517d6368c5f9ce3d16392fae35a8da6970b0fbc0e1921696bf1dbc00285d304122e345af8b850d6a2efa5c2c585000a2edc2bf928300ba0f6c4078ba1177618ec2e28bb296bf00142c281c3174e0fac9338bbb0b8a2d7a3b7c585000a174c104876f173a171c5afcb4317651dbe00285d30ede082257ec13f19811fee09f8d728edf161459887d3197234dc027857d0c6a34ec2e28d430ede203a3e9c5850b460e6436984ff066e13d4276816722ee171c3e98d9f0c6a025a3e9c5850b8e0e843e98d8b199a15f4027880f08061fec4eb813918a91f4e31a813f1ad6275c09c8c5085c31b4c367863304960b8213cc43d075105960b281fb04f21f4c5a2816504f22bf459887d30c6a2c425a4d2831a112bf613c81650fa6070c57e4b11826631f257ecafd166216ac027919b0f1e1f840998c8118fa47e432083fb07de2c446374b318da61b345984b118b8e161468447fb9a5e343c6b785c70b091f4e0fd800503862eac5c68b850ff62d0c5d985c7173a2c443e94b438da61b3431a8baf166308e492947fb838600142c28b970ff617a61f98ba084f305940fd833106560bac00281c30da21b3c13c85e917562e345c28bbb0b5e3bac2e5878f0b0a1a943f08b97094e45845d345e995fa2cc42e585e89663013c1cd86d30da21b3c0b385850af215ec2d08b31168a2d2435284a716852d260118c84968716bc02780230bb231ac6418c7516861f8a5a2c13318f12d0e87e8c0696631b443678b311b06344c35283f9094e359a598c6d10d9e100c1fd8d211a1e174625386a484f305940fd833106560bac00281c30ba2161413c8aef16622cf61f783fb1a092cc60028b11173909e66e48b31167a2eac5c68b9705b209e259ec13316631b443678c79190a31bc6358b430d4a124c1e391f1154d174600285d1171a2bf60998c628ba300142e885c5177617a60998c848ba3169c0028dc902ca07ec198832b05d6070c2e885e905b22e1463c8c6f07de460c57e45e98b4e07ec00281c324d21db43d385e909262cc4637813317392cc600283c707b62c441f78b1fa5062bba588c3db000a2eac1f08847a5062e5a2f4c1c30b4e49a43c787e10aba07ec00286d30d9a17a457e88470516186c0998bab176618d45d745e98b4e00140e18d330bd22c746a486a71a7d17a65ce84030bd234ba423c1c30b4e49a43c787e103f600144238afd970a31e41f78b1d190e1a9c6414847908e0f6c95d484795fa211c0998bb2908f1b3c3138b31108e2c7a57ecab9157a211e24b88470d5e359c1f78ba6908f361c1f78bbe82cb001410485dd02c909a669283e3177d05960b3833106560bac00282090b2e059436986d109ea13ec2c28579073612fc13486b70d72178c4238afd1622352459e83e318d6347c24d87d4967b2e1416d849b11bd2c465dd8d4307c6348257ecb8d19720f8c65a4269873609a42f1884789ea13ec1cd84bf06620cac17586cf11ba))) (q (ReplayFast.packedGroup 6 0x3741224b199aaa35742c585ad16321f8c87e827901ba2f8213cc02d04f1016e36986cd2649006e002819525622cf436986cd170210d421b805b0b2e006c30c888d8b2e17a400286d30da2059c6c78bed193a33bc44685790b8616f466487a51b1522364468893082e120c6b5401b808600142cb85e90da61b440b3874303762ebc013913d1b1616f400d85788e87165c36986cd0c322fb202dc437086a1d0c02d8be517d22de40288c6d154d2f9600281bb175e04cc90a8c7c80b70014331805a8e8710dc02183bd083a457c02dc0dd1792016c3a18be8970b03745f64b81967a001449e4897877a4df212ac005167a22442f48a4d077a1b4c36881670832165c4074195967a311444b82551892065435a8c5a832b31141de85e9000a1b4c36883230d9a0cc40b38c57059a2df40ca800f007200fc2bc8b81083a2f1450f85bd18a9225e00283230d9a0cc42ce85a12402314462b843514b2297c3328a2e84ab0ef42f4800506461b341988167098209542d085972402315c20c8b7c84ab13041de86d30da213d427d8255096a316424a889714a2132e9d7857884ab095424b8b85185a16ec74d8c3484ab13041de86d30da213d427d8be5096e3a6c61a8bf3099631343d387e504a92fce36986d10b7e15e444986a90906315a5f2c89714a215e42df8418970b1b443678493092e30b474d8c3500ba1bdc90d87a705aa1f9435282550b7e31325beca55149e19945164b5f8d020ef427a832b066213ec63c84bf05de126c16e8a3e96931b4c367825f22512d0e1c687169163074c91e480f8bb615e22f4c3db11622d0c3b285e9101e0fa41f18d08901f2e841ee8b968bd322c41ed8b430eca17a45ce880f1a092d0e1ed9283167b001427f84ed089a06ec2254b3196622e7469483ff1a5d2cc65988ba107ca2e9a598c3e907da3532593cb3d173a0f845cb4a9ba3022e841f78d28916322c402f84f50bd213fc23148dd9a66344c1ee8d5091630f6c0028ede908f0ff41f28d328fb734bc3ed8d668edf1dbc4238d2f07ba3532423c3f107be34a23b7cd051a120f9468745e987b617a43b7877b800a473a2f4c5e90ba20f6c3bd92831a2509262e882488e47001427f84ed183e1c8c228477b8bd20f6c2008b488edf17a41ed884683072ecc5c68335065609b45c881d1030517a62f483f307f60f6c00291cf17411c9617581648bd300142e8873317560f6c8e745d182ce165c1634183849e28720b2c6d10d9e172c2e8404da1f622c45f34005800a05940f8804d0306173c2c287250bd22eac399c3f51aa117a61fd85e88e4b2e5c3b78d12830701340c1816503e200145ce8d33080234a2026c04d030634a40b2804d03da338c0b3816511fe167402681f11aa2190c6aa4189a1de300a026c73302ca060c0b3804d0b4223fc0998c6f0272447c620404d8e6605940f681f10386059c46e877b0b9e23fc2c2857b0312061c39286411a2631e40138435009a4c8a392d1a70e4a1cd43228cdb19f633dc61c865315351c968d387248ef723742fb877b0e66060c0b281ed03e2070c6998cdf16321f8c87e813318de04e46208b271a0a009c8c34b2789fe13b4400921508a12376399818302ca059c46e80470b4623fc0998c6f0272457c62048dd91ba1dec399816503da070c593859d0312061c68b8cef1b1e2c643f190fd180604cc62891a718f92c9e46e818302ca07b40b388ff1207191c66f48ff8da61b441cd938891bb060c0b281f10da61b440b38d331af60e6c2e7859d0af11dee0b281f103da1dec0c1816503da1b4c27f833709ea13b40b388dd0c8e16ac66f8cfb19de0e6c2ce917691bb060c0b281ed03e21b446758d331af618fc1cd859d0f3235fa3bdc6450c8233aa399c18302ca07b40f880050da61b440b38bab17222e741cd85cf0af216743218bae830700140c1873317411cd625589048e6705940f8800503062eac0f68647172116de8c7846083070ef40b281f1000a1dec46e816503da07c43bd8ceb0da61b442db83990b46463c0c18d7e8b6f05940f8877b00a20ef4689802711fe1ccc8b7873500a21bdc2db89031b051cd61de80510ef605940f88d13004e23fc399916f0e6a43f46b38c071f6236046c186a71b0d23fe0b281f111fd1dee0b281ed0da61b443bd83990b46463c55d8b1f99c62bf631e8d589577191c31d8cf28ef701440e187430ef6347c09c8133187a447c63549058da21b3c2e682e90d491dee0e183ef0b5a01448e143c58c8e2e82185cba107fa2e9a169d0ef153909262c285c71afe33ac0c1c63f1aa10596002832b0662059412482d3078a0824662890505da0c2c6998183250610144604183873624146c182db0da613fc36884ed0d9e059c689877b030608e411b828b0af235ec2298be90b8e10f455d8d7f0c4e2c9a3bdc57d01d64bb436084a923510c2e0e18249078a331416989051b0648f43b691d3009e0ef41858d13004e23fa185c3c504920b4c0028209198a24146c181c3247a1db43d38fb11ace0ef48e9804f061608dc5f4802111fd0c2e6c1923d0ed61dec16d86cd0d9e2f94158830b02720e0c62692ed0d7a153c38b4905827e359c481c6af1b0d23fe00281c300ee23761ed8b1e918304fc6b3457d827231321e2c5dd02ce165c16381fb05a61b4c36885850af20f1468280270afa203e1fa8d288afb) (q (ReplayFast.packedGroup 6 0x93c510405b8036174459e8189005a009c039801b0ba203641e88423167a459c87e87e300b6160424085e90bfa2a7466445fd8902006c01685e902ce23fc2d08d8f1896025c39a8b10890307ac01643d1803617440168b3d0bd2001427f8a4d03d218846bd81d719922ddc2e78071227e09749c341e983d2006c2e8802d02ce33ac67781d70b3a23fc65841e9803617440168b3d03d2062602d8d7a803700b403980d9167a006c2f480051a0a0624699841d07a234dc0dd862117ba337c21b81e914990f4600d8d05031234cc06c802d00e6107459e85e9000a10d40f58a4c831300b400d8d0500e6036459e85e90da61b440b385970e8634dc21a86371a7616f42bc88fd1a921ae420d402d803600b42e8818919be036459e864500b634da0c4c02d0036174406c8b3d0da613fc27a86cf0c4234dc31b880f1a7500b600d802d173a038c06c801b120634ca016cb3d03120f44016805b175d00b63a18b850bfa1c6c24087431ad6059c36886d30736362c2e385790b42363c241806501b217a400286cf005a191c3198cef08be092c89f8c21199201544804743967a016a38dc39b0da61b440b38d171a3616742e385788bfb18ec06c448180ca00e4002823687a306241cd80d9167a17a400286d3066a1b4419581671af6344c5d581bb0b3a18845f488ff0af233ac21b8cc50b8e35fc136824f159a10341e88d6715a6131456841898bd2062412a8d1301ae307407180dd19d644145f4443b81ba2f62219d13f05a709749c742558c82036211bc40d0109062606c86411755036636986cd167a095400d8d290ba235440c4801b1a5217446a880d91a1216042f486d30d9e171c24086430c66338c11b825f17c232f41698278831318d46ac40d99a12006c69485d11aa22cf42f480050d9a03645f0843b1aaa10f40c48d5d0e86297c3018a0e831334242c0843d0722198431a8d59086612042fe81888903079c0f581d519c62e849578cbc88671b3452f8b4f086607ac2068ba088771b4c366936e886734243668d4d09062d6206cc01b1a5217446a88005007e064c2d08d5d03763554684858107222dc459e85e90d8e1b3436780d9031213042fe8a5514de297c20684d9086610ec26b8ba114d62994534851d026612043dd849c8bfb358c2fe86af1abd17f662586530b561f842fe8a0f10f617ec38d45fd8bfa1824447871a8313357468486cd1a9a120c52c8a110c12299206cc1eb03ce2e8406f8ce280372cf400d80d9031235441de88931aaa001427f84f503aa32f431a84cb1ab1224e31081e719c51d0e2d08005032600e40f58ba083130ef49be83bd0da616f427f84f50d9e062206cc3bd0da613fc27a86cf112e03642de81898c66031423140d9912e062459e805b01b235ec3a188918c8a33aa3a1c05b1af6161c2f48b49198a1d0c06a889117d1036644b889316922cf402d801b077a13fc27a86411992075c5d780d908c5224e59e805b112e06241de85e9000a1a0c171889313d61e4c8b78f9f0c823322449c01b000a0b8c4498a61196207a40688b8c94c3006c0eb81d101a22e42449cbd503a22f42448d24304f122360ea8cb08b1713fc27a84ca83132cf436986cd0b16344c2cb81890b16344c68483bd0da613fc27a86cf0c6e191468d8cdb101f16f4131c63304c6118a3a1c3bd0d0713fc9ca458b9a12006c59e81e719b6162c310c6d30d9a167411c86208bf3015c913458b8c82345a0c4c6191a2d006e00d8b3d0da61b340c493251a2d062600d8d090312190468944cb85c6118a170c5bd26f9062600d8d090bd218dc3228d1b19b616f45a482e11969006e59e85e9000a1b4c36881670312132c2cb801b086a203c526401b8996165c0c4801b167a17a400281670b161adc09e8d4c8b171b4c36886cd1aba2e04244880f0c022992265c18900362cf400286cd099616842c586411aba1224532860114b1162e6a88d81086a122452c44cb8312161c00d8031167a0e4c2f480050da61b4436686cf02ce132c6a8843514be22444478a61075217e42bc87930c6e169c3c78d7f0e36463c2e28cc51b061a0c7d944cb831219040c485870bd200142658c9d17c209e487e87e3154d132e0c484858c86338a0c4cb3d0da61b340c48255a64a35520cac6b51ac5062600d8b3d077a17a400286d30da2059c0c481950b4209542428a4f1126132a12ac6d30d9a18646b541958036062459e83bd0bd2001458c82550912293c20d841900b622320c4c01b167a1d0c0c48b1904aa162c244805b1af622340ca4b19800a10dc49e418980361d0c2f48745154e062412a47438d6a1adc6c387451b3200140dd8bf6882f463c9be4255800a363c0dd8bf4832b17a4002874303762ebc0288027260e48e200dc195167a17a400d825517420144013841717c22c647678d50963300149588d5d0bd21b4c36881670b2e2c646aa843d101e2e0258cc5970da61b3430c480f9122203a20bc005256235741de85e90376355420b8ce316322e045bc841a9703293c2418d4d16f31ae46b14b198c86354220bcb3d077a17a400286cd193a08dc2cb841d14aa29343048a0c84ab006c0ca8b1919c6095406f8be084ab006c59e819500b6355400292b11aba162c2f4843d04f2293487e82550fc6105c5538d5096332cf413b805b000a4ac402185e9066a0c8c58c8d511dda) (ReplayFast.packedGroup 6 0xd4495c4893964e2bba1d6c3ad10c109b61a6870b071d003e00788610c4a15c42b583ad0c66003c43080cf075a0e6c1ce80c508c614b442b826d0f9a432c41492cd10d5033e1cd839d0a6a033c231449f8a2e186a1d6c249093d0b8609c8ed884db0b841d6851b04d922461a08c94911f146c26391528fcb142c9db449f893e465a39fc349071d127e414870f2212338424f83630fc9127e28f85330e7e1a04387837304e60e6c1ce888f0ea2433c39587cd08c6224444984c70216127c26f853e9127237c17d88d091230d2406d838e911f45645bd88de911b4cbc3c5487b8e0e345242bc50710ad21de1f78e06909b0e0c0b0481b898e042c6f0480f86fe09ca3f2c36711751f661bc869326121f2a3e9c12305e11eee29987a58c6611923bdc68124451dbe15287348e9b1c2c547419383260b3a39ac67906a20b322c2c2a506f2455a2c0d051087a39f22b1c36d05d5154e0bf82ce882f0da485c439f86be241a170c2e10a7d0e661bc8f9a801f14a4007839b073a0e6423180d708362132172c5150a561c242a841ff851a43ca0f4d00f1f0208ac730418986de45fa007c1ff03d20f6c2b5856307320b94007818907ca154c2f286b3038607dc356904d1fc2413c329805d082d062600782e503fe07a41ed856b0ac60e6c1cc855320720e7c2f286b303fa07dc35690410e9a3f7c82182b905b611cc469858111c5003e0ff81e907b6005400783df07e2062404242e587360e64172455387360e642a9903d07fa40e22a9c3eb07ca4122240c5270aa107fe1cc81e90ef6154c39a81f70b0a3f8c0fe874d03fe1dbc0e1848120b516161cc85530ef607a439a81fd0e9a07dc0e1839b07ba00cc7f5805d05ca16cc359908f0b0a42323bfc0d71d8116162c2919a8aa70e6c0f4839920761dec2a98fe903ee1dfa3cec0dd1ce5154e1cd839920761e747d0877b038607a483683f320f207fc80680dd0aa610dc739479d87360e6481d877b03d207f43bfd07907e641b23bdc1e907b6005400780848edf40441ee90028e9b0e6c1cc913b01291d0e1128e808e6b1cd482383e1210d1cd61f383dd20a51c8e9b983ed08060fe481e471b8a5e140a2e8c3df07d6382a0f4c1e90ba1188614980c5203517f628b86e88bd30fdc70c45d187360e642e88e091c2e0f7470e45d187360e642e883e907ea40ea2e8c39b0732411c1f1906c8b43147c1b1874c8b0f14a4450439f87360e741cc839f0b0e0b942a685490ede1dfc28145878732153c2a3854b1a4a348c87145858fb247f22c0d37f226506260f4839b0732070c81c83f720de07f404a839b073240e41fb906f09820b9435985b320e641d415c86530311105e8cd82db0ed61f1454f41e983d20e6c1cc84168aa7037406b8e730aa63afa2bfc3fb2151120602e83990d6616cc82b90590b1a466c3b391231f2210ce06e8e6a882f105c70283e51c0d105e1f883df1c2907a61fc81e8852f0d2c14b932088230a0489843d1827a3c621e2c54f20a109261cd839d0a6a09221d6c53f0a36147c28c839b073a092443b42e1898e09b6266890e84ab1b3c29590e28493030c23141e987360e641ff83ed2071079e07180dd03af39dc04a8225202101de2008581004e0ea48c48076806300c42c781d9267d073e2f585ef04e106862ae85670c39065616d824f034106262c68033075a19b20c1c0f7127d01de025840100ed05e609c8f1a81b30d1c301850b0dbd0356112802b087205e48b2873a804310dc40d401ba1fe14540b040058da21b4c2f4801b0732168c2c28021000a3534400872319c603546a880d9231e2bf206cc0d9097a04fc5d040d9997a079c69492670c7a357c2e28d5881ab062400d40bd8d2a12d2002c0bd004200146a840bd803610449414005804202f46ae857f000902f60108194800b174c010801b0b0a169c0028e590b4617a419183310cc20b344eb8d29100245ec3918ba11f8201448fa405b83ce2232010c021074a006c204877a805b0bb45dd82db0305008601680210036161402d82491a66337c2de863f1a75016e01680211206006c2c285c7157500b6010802d0036168c0028167183e34dc5d785d111fe1f4c6bd4021803603541de86d300360e6436885a3082e006c2c2802117220f1431f8bab0b7a2eca010c02d0bd2001401086470c7e016c6c58ccd01b206ec05e81ce80b7006c2c285e9000a16f46bd8cc5037602f45f44021805a006c2c285a7000a17a467781bb17aa00840eb805b2309075e2de8cf31f7a287a0e7cbd50f4a2fc20c4c5850ba20b8206cccf3039e333206ac7231001016e0398fc0805b001400d8bef100213fc27685f70146114200dc005003600b45bb80710866006c02d85d101b20354448402d80b6006c2e8802d01b217a406a8d13198a009c2c38435009e0ea43ce873903a601da06ac25500b7006c2e8839b005a17a436986d102ce1d0c68b8d7b004e016c6c585c70af216846c780d5199216bc0eb804f00ee474c3f28b1c81ab1d0c00d805b1b1617446bd80d9000a01c489f864719dd016e3a1801b000a0cd4195862500b633245bb931b0e86006c02d8cc9000a2ddc31282d280b71d0c06c805b1a2e10dc5f6801b0ba235ec01680270bd2075c8ae863d18420354677405b80362cf400283350656059c02d8d170e361674310862511fe336c0f4826d196a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa469942d385a62dda24dcceb19c60f9c66f449983ba071466242bd84ee06dc11388471ad509a60028b89044e2eba0dbc9031aa9067600281b7033a328a0dbc227044a2fb20d7c005066a0c8c11f90df11bd06761148bcc832b00ec8e841658f521ce437240b58ca6163433687f90e4e180c335405f80be2efc0ce8d87016a05946a48667032905960028cad0b06077c01283ef237204fc3f18d77224606ba05ac005195a06746c3858302ca02d402f8bbf03be369c2d58269036e35241f791b9026604e43f08c8718b645bc07592a316dd09a60ce8da70d7a361c0028cad00be2efc0ef8cd7040e22c4588876707f6448c6928f9324e2316a0cec05f177e067409f8d76833b06743588da6833b003c0b280b5000a32b402f8bbf03be0094369833109f61adc6d291fd0eb21e3c4588cd702d2170c904924a82cb05940ce8d49036f173c02f8bbf026604fc64393a71aed0676007816502d2017c0028cad0da60cd43688323066206746c385c30af20af42c985950b224d7c0fa8da504d2366467f82410572089c53e41af893205ea0cec005195a160c02f8bbf07de077c01291b902721f8c62d91230339059616a8005195a017c5df81df004a0cac1988cd705da0bac33381b6816b0014656805f177e077c012832b066202d416a8165035e335c175806f036f35247d98767224647f409f8da51aee1aa424c92a11b0d06be05a8005195a017c5df81df004a1b4c36881af00e206dc6a4879b057a361c1f7930a857b0014656805f177e077c19183310b2616549af8da504d2095e15c8a2c82cb0cac19882ed00da0bba05ac05f177e02d40368194816b003c02480130da613fc19b84f509da335c05a8da704ae3524037816522ee321c6bb81730d8a167c16c8d87057a349212bccd70b7602d46d38005195a017c5df81df004a1b44367813f1aee1aac6d291fd0eb21e3c6098c97190e019c2558c290d4a095c2e28da0816b335c0248005195a017c5df81df004a0b6c8cd8767224647f46d2849b00de352405a921a8937017c5df81958266321a05ad0d704d1017e0028cad066a13d4195833109f6038c67f81d9016a017c031806500c230a41358cd71a92321c175824d05b228746d384bf09362af205ac005195a038c67f81d906460cac19880b5032a1dac2aa86b10d6e0bb416581f72526060c62d476b800a32b415c86b71b4915560ca80b5000a32b40718cff03b20c8c19886b71b4a0b2c2aa9293100e316c93e8d248aab003c3588da70da60cc427d81f72412498c66b4499800a32b415c86ab1b4906566c380e30329094e01b91a6832b33fc3238d62816b35dc05a8cd704a61dac24c819502d2155447f476b816a335c12985b3016a335c1298d770933361c1fe8d6284a735dc1298169032a23fc2bd8667093215562c986be8933369c0028cad01c633fc0ec8d8704b61f8c8918cf51f262fdc90a8c5a832b003c0b48d77000a32b40718cff03b20c8c195838f0da60cd436884f509f635240ca84990aaa12d42e68e9b05d215e40fb86c50b32167c6c38d99048234941138c65151a0bdc54845559aee35240ca8499000a32b40718cff03b224146d384952662294224ccd7704a704dc6434195801e05a436986d107d60f7c6c38d250b8616542bc40b59aee001465680e3032a321c05a8d491572094a05ac00f190e016416c832b0662066417586d30da212642e585550b6602d446d85788aab06646bb8005195a33fc0ec86d31b0e080c36282bd110a195c6924499990e06646bb8005195a33fc0ec84f509f6369c25c8499220e080c720419581c633fc0ca87670ed6448c3e287a70cce369c2dc82db0d860014656910709261a1c2aa8e3701ba2fda3d3c0e319fe35dc0ca876d0f4e35247cf8ab987ca358a50ec005143a2ae42d98e9c832b001465681d9032a35242dd8c3b01ae30a20cac005195a07643338da70b72065461d8da108be30a2588c32b06621a04176916a95fb0844462837506722ef400180670bee21ac1204aef801e0dd410882a50f3e032c0a583210cde007498092c88b7f0cb418f82c882fb16fc0be85e495a3003c04e93528307060c49a48c7801e16743cc486b801e068c0404839801646fa21ec839087a39dc21a8e6a887b10e421e904690734224740843720a920a6108839a8b0f0a9469e45198d02231a124c211051e09c2007c00f0b0e09221cdc37b221d0926124839b02c111861a091ba873b14ac37e439b8736003c23280c501520e7423085330a32056c414886b10723bbc6ab4acd86da488a55dc51d18a52a7e1b48a8484db0dcc1364a9d9d5e4cec81b47ef86de0a343f74a738e163dd2537c713115929961b58b7a94c30e347c381df1bfd29668a38a2183b2071c8a24a1f869a4c424ebc22b044a4052487c0051936324c2418ca88e531ca436f4903800a02541138ce291bf0cd446f490187ce100470248fd800a08fa471ce3f086e3b52469d05120ee0f8c712486186921f2a42bc2271cb50eb61b28c6884ab453c96640cf81b629ca00ac35d2769003e06783ad019e003c295839d0736118c00a80d30a96095406d80808ae3028c88e456ba762150a067c56b0ae218cc067800f098218941cd839d018a118c294886111a6215c43048df800a0902469c82910d623461b590b89177414483b83e1213122863898160912f) (ReplayFast.packedGroup 6 0x49420cac05f000e038c02880050ba6080c02d81950d4e2bc4120c6cf14ae0cac19882eb147613d427d84b90b6a29420cac32b0662001c071805105d600142e9820300b60c8c36682cb032a28ec5be8cd105b2320a0cacaf1000d014600285d30406016c19183310cc60b240ca824102ea28b451887690cce0142120c663000a0cc419182c9066a1b44366867f0b3209048e8803501ce24c2131c13718bd095e6b583fd1aa9076e15c8d7080630ae469f40078062038c00340b585ba318a028c33106560bb400283230596243c02880b50906334412b8da2816b0cc419582ed1982095c6b9405186620cac1768cb504ae3482003c00700be00c400283230d9a0cc40ed8b890d722e9c028817d0d662eec1658bb70572098c2e18a070bca2ebc2ca8b97090602d45824263977600145c4832b06622e341768257838e1622028c1f500a21acc5db4051971a00145c486d30da20c8c19583310cc20ae416580510d5a2eea028c00f0d020b6c17688cb00a1076e003805f0d72001413180070062017c0ed81f504ae09a435687fb0d5a2fac198832b05da001419182cb027e330415c82db15bd09a600386b300bd095e59880070062017c2e086b303b607d436986d10d5a17843cd9107092604fc6b88d730faa33020edc6b902fa1acc0ed826904ae2cc41ff83f51112343a12bc00506620c8c16584ff09da095c15d88890eb6112c0ef86cd14aa2df452686011b1d095e002833106460b2c6b881df04ad0aee27d84f5096a001419883230596077c5168a510572368c24a8d3e84d30014131c13f1935076e002809502fa1ae40ed85951112179459881df06620cac2e182ed09f613d425a86cf14ae294451d86850ff5076e0ef86b30d7235346ae93671a1100c6003805f00621ae4368805f03b61acc00286d3066a0c8c15d83a10b2a16441208263000a1b340f2826908a6326c6548c9307f22df2229c453044e35ac68b8d8f07f23c82229ca0d14120ae468f83f91ae109a60f28005171209a42f38bb683cb00140f243a18da21b4c15d83a10ada17920f2c1d903ca2e221d0c6d10da60aec1638f2926f90aee00792e700a1098e6738cf719c6067466d8b9109060ffc57a41db800a0c8c19886b3059506760028c8f057233da0bac00502ea32a415d8c3082eb0ae48be40e7800a06746478bd5045633ba018c00f000e017c00286d3066a1b44191832b0662037407381050d7205d40b485c303ee15e46818f270cc6164c2ca859126be035c13886250d062f9c08e81db04c60e846738c9b1a1e31246b8843d091200c21d0c3350646001411f86cf074206dc0ce83f119b50e862678aae84c7350427684ff08a60cd41918005047e24640db819d191e2f5466d9347086e25e20edc9231a821b3c4d5417580be039c195833102ea1ab41764175801e018436986d102ea076c04285dd0bc205749a541db82ba47020bac6d30da21b3436781752382056c38b4175801e018404285dd0bc21c5c2bc815b2655039e02f86b900be1ab407340ff8b8607dc79340e781ae13d427d84b91b221a0a028c5dd251900860028cab056e3162003c05f000a0c8c198826300a2008400382c901ba001464f8ceb066a0c8c5f4823f044a252a003c02100a2001407f820300c60c5c64f8ceb03b2003c01b8005193e058c19a84ff01ae037460e809117d2354406a8089003a00ac1128d7b01ce03ac0ba8c790eb21d74029873d000e1cec1c8842f1f5a344a010c051000a03fc1018317193e33ac0ec82b90aaa3604689802101ae037460e8be91aa216ac06a88ff0b3235ea010c005193e03745f480211aa103fe0288005193e33ac0ec81db1a260e842be8a2d056e313401b80ff010915f60ed8d1307420144002832306620b2c1648037010a018c2be41db800a327c67581d906460cc42aa939d03b515560028c9f05720adc6c0927118990e862aa83a10b5515560288005193e01943368555056e4a4c626466d80ca0014191833125260b222aac051000a327c67581d903b6344c2aa866d1f6e1a9c6b38d131b02120c518466d998a0cac1988d8305da16222aac32b06622f9c6a883f11ace12a40264051800a327c67581d906460cc45d5820b00a20b2c6c082b9145a1ccc0edcceb000a327c0d78a09044e08943364051800a082c5d58c9f19d607640288d510f4e076c66287391622360a0edc88b11fe16643228d7a80a3001464f8bab004a082c67581d91a661554028857d0e4e344c2c7813903b631345f487671b0648545af47679d362d122bec005193e33ac0ec8cc516221a9c6c14555975634cc1f6876a84c7001464f805f01c62eac0ef80250afa331402782630aaa1ce46c1919b0ece448c8fe8d811aa21e9e1ff876b8d6a359a399c7331a251ce63338b4484c7038c2be8cc5000a081c64f8bab03be0cac1988b111b06098c3338c7905d6471a131c0e30afa33140028c9f1756077c1038b111b061b4c27f84f50d9e4df42e282628afb2eac5a28bab0afa2f9c25488c08e4f49c462686b5027a359a2becbab0e4e001419183310e7215f493882cb225d1ce6075857c8e4f2eac69980511a26224c09c8c4d0e4e48545f44727800a327c0ef8d510dcb30fc8c4927685a707cc95782d28cdb2fa486f8d7a8cd700140ee81d119150c2e1858401080635322d5c7c911b9155654d8d511756)) (q (ReplayFast.packedGroup 6 0x14400385d3005e1b049a481c309fe13d426581c309fe13d423580c5037900be00781690da613fc36884f50b3e23fc2db40259d460bbc0dc402181be01440b4802111fe167c00385d30d82037c0288169004223fc2cf800506620c8c165859b17ce00940d784f50d9a1b3c27d8667005e28b457c8afb0d321ff45d8913713c229f45f18347101632bc57a402f8cce05a447f859f005e04dc15c8c82805f00141314021801e009406f81af00a205a400385d3000a1b4c27f86d109ea13b427d802123be16b40178031021e17342bc86570af605d48dc80450fc245bc08383c718be012402b81c105d203ac60080c72221043e00286c124e204f4618403180a2009401084fb09fe001427a84ed23be00bc00380df035e174c191833100621a0425a8af727361b02018c00f00a2009401084fb09fe001427a84ed23be00bc00381af02d21b4c3688cab0b9a15e42bd83c0805f00142498495092e32ac4828c5e8043003c003805101be06bc0b480050da61b4419184f50d9e0cc427d85830062167c93885790592169c2e685d9096a1f8c8918021145a2bec57b817b036200bc56f868518b1008600780070b0601440d786d10da605a406f80310b3e15e493885cd004a008408784950781043e15b8c408063003c003805101be05a42e986d30da200c42cd85790b9a1b02018c0070b06014401281af0ba600c469b8d8f0b5a46e415c87e30fc2448c8b786c102f6041c0008c7d078e124c4824031800a0cc419182cb000e160c01280df035e043c01881750b5a46e402287e122de041c15c91a71905043e002833106460b2c003858300a206bc087817714fa448c46f87e3169246e431a8d3a821f06bc366860315f1009606f81af00a2001c00284ff064613d4276833109f6326c2c181e1021e34bc8dc87e322463e4c6249271059635c40ed91fd145a05dc012802b174e2e3c0f990df19ce089c6b5410f800e001464d81e116e6037c0d7805102d2174c19186c70d9a1b3c19888ff17ce166c2cf8d6b059635c40ed8afb145a2be436b86c10d321a0433387fd15be31d45d8913706ca0b5c4f08a7d04462f1a06fc1af00a205a400380df1a1e065447f810f0fc609043338c7502662e9c1698b0119cd09060028c9b03c2160c12d8d72821f001464d803303c2160c87e912302f6043c0ed4195800a326c01981e10b061b443668d2f18ca46e415881db0fc643f433f810f8b3235ac8c38d4c81bf06bc028800700be0654129858301be34140f085ad23721f8c3f0912322de3e4c083813f187a31ac5cb866303e6336c67a843a81bf160c0f0876301be043c1d58d3f04ae00cc2c186d10d9a43f4891817b056219fc2cc8d37230e34a2087c5830da213d436684fb173a2edc63291b905621f8c87e9123182e043c33f85990d4e2ebc25a8bbb0c1212545aa40df83c21d8c2c180df1a7e090412bc7e304b61a9c6a142419d3e3104134813718dd037e0f08e9f0ec6160c36886cd0b5a31948dc82b10fc61f8487e916f020e095c15d8c5704f219fc06f859904810aee1348c7284f31b443668c57178a19fc13c859918a1095e2c191b90fc61f848b787450bf2095c5e48bc504d303ac01b84a484af03445fe921517f1094e00284ff09ea13b427d8c9323be025412b8b8904a6191c647425783d60eaa129c005255e18ec653419580a2001c002819504a64cf46474253800a0b4c09f8b88832b01440b488ff035e001c0ca82d31692094c68d863b1a11094e0f0857b00661d8c129810f22461f8c8b0825b0b522ecc6cf81330cce3202129c57b0d9a087c12985990c3e367421785a921e2313a129c4ff09da1b3422582531b1618ec6aa42538c064b2a0cac00f00a22f9c0d78169000e174c00286d309ea0cac36686cf09f607840ca820b21f62ddc52a8a5725e61a644e686c117c6491c40581b7945a302c5274195800e0784028816911fe2f9c0d785d300be06dc0ca82570cf6094a12bcaf319ed094e0f08e9f0b3213d427d86a70972094c120cc510c8630e20cacd1f19b6190c0ca41b78cc21d8c3608667026e31aa0d7c00715e2001c0288169035e06dc47f859b1ad60c2c169864319cd06de2e987da835f0fac1fe8d2907fa05a447f859b04ae0c2c1698484832b167c2cc8d1680a3001c028830b000e174c0028051040e016c19186cd066206541658b7d17d62eda0cac0070ba6001402882070d9e016c52b83310656017c35382ed14760d943308195035e0bfc52341af8d9e295c3668a55000e017c191871514a6142c0d780d922e628342fb88de835f1474405881521961eb4378863b0a81065602f838d04ee001c2e9800500a2081c367805b14ae1b3452a83230662291c0ca8a2d05961984527850f26b5065613b80070ba6001402882070d9e016c52b86cd14aa0cac19882f714760bb434c86810a8a294202dc00503c207546454051800e174c02f8005066a0c8c195833101c6016c1018051032a06bc0db8241141a1a9c1658a2d033a09f43d18486836f00ec195833100a20bac00285d30406016c27a84fb036e09a48e684b684d30cc401d832b05d61b4436786a50aba49e20dbc5d30d8213ec27a84b9007606bc2e980050da60c8c27686cd066249c493682c901ea0ed413482bb093606dc15e911685771b3c5058a1914262824342802084d301941ec856d15a2) (q (ReplayFast.packedGroup 6 0xc8c2d541cb82d2059c24c8ceb191e072c658449982d2059c3358499193d050e0b5816d02860d3419c84ef000617dc9684143828620c216cc6f10c6e150213ac16902ce167a0a1c27505b2050a1c5c6030c0a242a0a1c16b002605b40a1833885b30e2c13a866d01ba059c16c88571cce0b660b3822b04523e3a13ac2d906924b9c13a882a85b30e3c0b5816d07160b6419c466d800619b48754671818209aa336c3490cda09d6183815b04ea0c04465466d8cda20ac19d88630106056c0af8849104a2174239893a8cdb05a40b38201105519a60b48013003205b409191b1024d158e0b4816d23dd09d60b48013003205b41b6827502d205b42b146578e1a203a08ec16902da0ddc08e869905e917e60af883b060a210a2f3c0f7107517662ec85e71e1e0fd478145e787c60fa478245d99b7a36ec1ee8dbe890b1c4424245cd91960cbc1a685b785f60bfc466432f85f616ac41d42d9801a00642d580f90b6e20ec00c8013028e0cbc090816902ce173415b8c5d05b232222e6cc3305b230aa2dbc83f065f0ca40a38169002600640b6832e8b57003400c816d02ce20222c4c28b15f9140630188d4890f1e2426e926a865f0bac13ad34505d909c61ba827483471a7c24340c9835244ca045c06700de4402034c36f069208442d58069065e13dc28083210592068c2db8bc280d316241b78211069243ac86d80690192022a0cac1951ba204e476b4195825e04cc6df40c986de0d242d58069047a0b3c1088c770b32034c138819504d5022e863818d007e022a034c5890f3e0dbc86d82110692439411f818b00d20ae4064921c80d30d24108823f06de16244fc859d18ee43ac12b915100d21fba2d5c2110b120d241b785ab19fa0c8419c45b780d601c413545b58ba238122d5c36f0b1200f406580fa8b53378c53081e103d637722d2c051074216f420c459f8406296443e458986de0d241c7815f02b61624198800505961b4c19a86cd0d661a9c2cf88df09fa08fa2cfc331000a0b2416586d3066a1b34936859f01ce19bc90a80dd01a603ec911820b002248722cfc6d31062255448c895904b6141c2c5c4cd276e25322c4c331000a34722c1c52d0796188a2bec6c90a1e1e022bcc07d01c9159e6ca8465020a18946a04555898e14fa02dc05b0e0113fe28d82d689f71a7c34d8050899718c490987de896f14a425c84e90aa112961a090d50709126e348867108d6121a24ac2110929125e1088249051e125613590e9118e08fa243c52f0df9121628a92068907042c5c1446b8c5a18a4028445387ea1b920b2c5bb02ca2dba225d1fd0ca61d64924868688770b7416c8fda88533d0416d8f34878f1ba427384ef0e0243ac0d7404fa3ee46f2013c02707ea013c99141778ace0a942b4855d02ed0f065f78e85089d0eae1a99329263a43fc306805080b7171487f85eb00b50e9e3498bb4874b16f492643a18bd6171c028430b86820a249a742d78a0e14fa169c52506d6433c8658d570de202a43128c36857b14cc215862908cd054e2cf86ec801f003c0a9408b801e022a15dc00f196d0ae60078d3884f3003c34e40af801e02ba134c00f247d098e007870484b7003c9234257801e4912129c00f22350906007909c8447003c38141f3801e4532066c00f019907b6007866883b7003c66141bd801e33720dcc00f1ad906de0078428835f003c3f941a3801e068a0cac00f0f3105de0078c8c821f003c34b4107801e4bba081c00f241902de00780b6816b003c904405f801e467202dc00f020501460078578803b003c00e404d8a5e1a4437e402f83da3a22016c2db016900860028cab0572368a003c021000e1abc02f400780a20134003802f01b6016c06b8a9b08be00b42008b1e805b00142e9820306620cac016405b997a100406b8b8c80a30134003802f00b6008426085d300be001419a832b06621abc35a82ed021e080c1358051020e00141988323059605dc51483051471041e19a832b04d6001419883230596130436686cf191632c46688c050572153c5158a35146e286c519835f04a2142c85c4051866a0cac13580050ba6080c198832305960bb402d8715020e06546458cd1057228cc2398050832b00141988323059605de00282db19f632ac6d18c270572093450d4107800a0cc419182cb0d9a1b3c5148a43148a29040ce83450c860122026c02f000e174c002804d246a081a026c007005e016c010805f009a1b3c003802f00b6295c3668a550042130402f800506460cc4285851d0a7e1f3c86986b5059606da026c54f14a50126285851d0e5100be0bb80070ba60014083820b009200bc68185c9009900be0bb80070ba60014083820b0092017c010802f09fe13d41958331004a01a4231417780be0084087c6cd0d9e037a083c05f000e008401783a480a31b343678a1b146a28dc51983690a162a12024c04904be014206fc54f1685031e28787b480930124010805f000e00bc2c58051800e0136010805f005e4df2024c0070ba6001419a832b04164c6400381a90042017c01783a70d0500be0b485d3000a0cd4191832b09da1b3419885cf11fe2f9c9d384a7009a0bbc3fe86b5005e097c10580dd173608fc30f85a5006300ec1da402f8b9e2f9c198832b274e013425382ef0ffa0cd419586cd0d9e135498d82910e2d008601081c301be) (ReplayFast.packedGroup 6 0x1b9685e92d50df91b5e3888f308d8f062c15c469f8b2e170457043a780e20e9a34ec6bf0b661b1234dc00b0012049a34bc0391f191a0e2de859703f61792243c35d276a121c9d9467d925a302c493466d898e42e2335c305145d192e1828934892f09a45d842ad86ea084413581b30d9a0d4c156810302924b1a156c3530d9a0dd41088321055a125a2f3c3cb24f51746283893e80b3275c731402380b2008a017c005005d17360a38e4e8b6f1c3c3ec45ab87da17422bfc3f30afd167e1ba859e866b09f419a43a7800a3a3a1c0c35307010c4e1b69132837b0c9c0de42a18e1a0e9a110c22b0441075618982a080470754011425b86ea096a120c52d04810b4611c82d08b3f0a4c996425d84ba4682131c37904c51626006867c866b0d1c688432f8b223ce20dec33503790c5e29784fb0e0109461a6837300b71c2c02d8a7283130dcc387827282870c5c2b9856d02d205ac0b6816704ee0624128834b26ee08fc2fb80030b3e16241aa863306da0e2419780d304ee050c769824d1ff90cbe1a5832f1171167e0b5816d0d9e0dcc19c458984ee13f61a584fc84a30c5c13b825126ee0d4c2b1c283108509460c4831702d6059c13b884304a20c6c11f80dd050209dc14492e71101094613b85f7000605ac0b6825106ab1b34993425184ee13f41a7830507150626128831702d205ac0b3827710860d2c2b1818884a30c5c13b82510612167a128c38302da4b9c041800706aa09442c483530505167e18283551105158e069823e862f09dc18b887d00420c2445444fd8ae615940b58167047e13f49bb4099805602648b44545867e20c225dc58f004d0e060b581670701126626984ba809f0f2c027443b86be0d6c46443878e8217e2138c16902d609c21c0c617048d0ade18d816b02ce487c2b9856d04c2036c232843b0bee0a3c14c838706ae09dc1c08379056e12641ab8167110221b444e852518a6208c397838522da0cf444d88830dc24dfa24cc38705320a3c21d85730ada098406d846501c60e042b281690026006424c85e50d5a0f2c3e945018c4e350224cc16902ce078a15bc8bd110e21cc47c85250c4e314c40f88210e5a1d5432585d711ce0f2c15b43818ae615941c086f908ce10943838618887717dc06d828f053215cc2b68261070e0ddc1bf853502ba119c212883502d210ec44388d911f223cc47484710336189c7f7443b90ce213c42e84710fd61474406442996664b321c5c28311990dc6386827286471aac167431784ee00b2141c863064617e418b828306ab0d3c2d5432390c60d040b5885d064609dc1408289050620d441592f1104a147c564884f014643941aa432386460d56182883a8647218c18bc16902da0bfc2d5883f06360bb41cc86810d32219c2a28858850720c413b8283005a20aa17cc6b3062d0bae23987fe85af147c8ac42c59aae49d496642b796f623ba13ac0c317150796285853e833b14743784175899a0b5a08ec50b1f85039e2f38852805b4b9c18b802102d205ac0b380e70d6600b40f280d704d60dec0ce402d862e178c07386b90d5a4b9c0b48013003200b408e812102ea05747e9827508e6212213ac02105fe23ca08ec31701ce1ab4359802d0cd200840b4816d02ce0bb408e819da6fe17e40b04175802600640b38121114e236c0ae88e108e613440f3402d82d20bc4016883e81cf0c5c2f192e7038600840b4816b02ce035c073817503ca09ac462937f04a105d60e1831725ce178c07380d7004215cc2b2816902da05d430d861d0a2e1ba444b831b0bf20944175816105da1a6450a81570c4505d60e1831725ce178c0738021001a00640b38175033a4de4128c5b704e9067618b86b125ce035c2b9856d02d205b4176856305e20de43ca87a482eb070c18b92e70bc6039c06b80dd00421afc0ba85b3115505d618b85e30aca003493c86bf062e178c0e185730ada05ac0b68167089e05d41c588ad090a1b9c0ce81611cae23146cd8a150f4905d68178f89200e405481083f10ec5039e06b80dd004215cc2b28169001a05ac0b681670d6e1aa407385ab0cf20b1418d861b24f209ac176844f03ca05d41c58efb1f12401c80a902107e23a7a0bac8a905fe229a073c66100260204010816902da17e40b088bf25e2079407386cd02ea0c6c176819d8b9a16dc12841758ae615b497886330032003407c816b02da059c19c8377065e232c45c88e50c4e0672073c5730ada4bc4319802103ca159430d835501ce227c0ba88b481cf004c040816b02da039c2db833906ee09d64658251860a2362127c347159107960f2889f050e22f20f2c27d050222a2016c43b085100860168021063616aa0e5c16902ce1d7c7c7417584ea189c81b86b3206900b60108371005a21bc1b8836d05f621c2016c02d00420dcc46b836d05f62392016c021005a0dbc0ba402d80420db441f802106ae20c4016883a833b3e2c15b8efc82eb22dc1b6836f05f622e20a1c625153a09441278ea6805b0a8c0a286cb26661d3c6cb4021893217e40a183230d9a1b3c2b98565071e186c01081cb062e09d444d889d113214743018a7f19de191c6bd40218ae61594366861b000e05a4006816d0d661ab42f182ed05f2039c0ce81e5110622140ba8021234e00b20cec6cd033a140467741e581ba079217cc8a310fa0be445344998286)))) (q (q (ReplayFast.packedGroup 6 0x20ca27dc4f506ba13ec156886489f714ac28a87092432204c41e82f7108113de17f88408937126c42884f70a4a2194172886889ef13dc172886489ef21940a2826307220e5c1ca851510962154434846f0a1a1b2c3e087ab087e17dc302883306a64b5a24dc49b0682098c1c883951096214464a860108de1e1a131c26309eb057441344e5854a366a006c28f0019098e131871109c913ae4198837105a3a6442044e584c61454271c4d9240d125e1c883950c7218fc21f426384c6219442d88550a4605141cb8395098a15f427a4263892e136443286c90a4e1544274850507964e34082826306d61494271426389b2125c43485270aa20f2c88084e9237a13ac7da86290df6035c1318d690b2a1082271c145072e0e542728757029d125e24b870d122a149427189130e2a23dc9c987510e5611ac262891089c7125c386891509b214941b58491892202a40a88cbf0eaa1a044109115079612668e48fb4892f1c3424b852510d1125e38a870d093221a424b850f10a9125e1ae8145092d126647d8145072e0e54271836b103a1d3c5e3814f16f61a04082849911e113d63dc846a89c715f447644bb8d2246f224fc5110c0245e224dc51110a1125e3648397072a13943c191790e5e20848b686390de112461e58566891f14ac386855088d70e5c1c9810b0939114e1a491928877123c26f849082530d4433c8128886b198486992e8882b170423244079c66074c7fb43ab8cfa24721d0c395072e1e021cec37525b5031e2668c0b018e2054271838b8f5a05d21c4c06b220d0e0628a86ec80b34da402c432f838e466a18bc03b082a467a145c28b11890be62ee817f218e0cbc43f82150ce60062148c37505224b6a02dc373069a145c02d42d9827a36e2163c78d0f5a1e24865835f0a3a142c16c86fc856f1c341ce42ad8c021ce2141c52923cd09a66c6817a83df07bc34b400d801a0ab202dc00d00b50946006825084c7003418b425b801a125a12bc00d0741094e006846a8483003427d4223801a16920f9c00d0755072e006849a82ef00340bb41b9801a2bba0dbc00d15a1003e006800e835f0034163416d801a196a057c00d015d05ae006826882d300341314167801a096a0a1c00d04ad04d60068252821f00341204107801a088a081c00d03e5033600680cc81cf00340dc40b7801a06da05ac00d035d0146006810e805b00340834027801a040a010c00d016d007600680b4803300340284013803a00360168019002605a40b6800d05da009c010871309f900360098169001a059c52c80190d664dfc2fc80e7004e0ddc0b040e787120062016c01302d200340b38a590d5a0066006816902ce00640e681d91ef9009e00683090602236200cc00d0026072a006c143002620ac016800d02d600640b38027026a439411f80f906a60e2c073801302ce4adc78040e7905605ac009802d026a43940138167047e0d4c1c5800d003203e40a182f901ce0a0c77f88f50cca23aa09ac013056e20aa013c82b002605a40b38135004d0ade0b481670269050e009882b005a087c0a142718d2232ca013c01302d6059c93f8020802715cc2b282b70026038c07080db04e20a7414c8293080e009c21d861c804f09dc0b48167089e0e0421a88e9115e230c19f835b070a1e243bb80271ff6114c7e64027841e17fc31b8259093e08ac6f380271f39127e72d8db1097639c221ac44f02ce1ca43998453087210d473844539da238e4743906700aa114a203c565001a0eec138856501b60a4c071800d24f2101c2b9856d0f76188a21dc49f22190e1e0448098870339f404a8ec720a2427c044858f0456160404c4271856e20aa009c38d01c210ec27a8517084a0adc9288271110e0a4c1c08271056e221c27a843b0a2e494488680e301b615b42b9826106521094009838684e310ec27a8517221a494421280e30ae615b4009827109ee0ca413080db070f0e1c9c38407880e4d5227bc271052613d421d851724a210941c0c0db0d9a1b8c87584f7028e15cc2b684670c661c240b0427189ea10ec28b92510dc60e0436682b704ee15b42b2816902d615dc0b6829f10fa0314393833f113a0d7c1c2878904e2076c87b814710d909c615b80c50e4e22741af843b09ea0e0443e833f04ee0e143c490cb0ae615b4130837b06ea09c47238885022222521c0c0a3070113d615b84f50a8a0adc2b182930506221a2b1c545053e10ec2b285730c36038c0708565001a113c93c85e326a9151615b829d105510ee1c685630e0e0adc334871d0e7609dc39e88430a8a10ec1c2473d8f12432c41a88671576057442e473b856e0a4c415471d8e220582334c66902d6059c1a9921e8cd315cc2b2861d09eb0a6441543878ae615b4232862304c213d429985290e3a43aa15bc0e301b6070c39d838d056e0a7c1c3866917610e1e0b08843070e0a0a15bc73b056e0e3439e4669838615b42b2816902ce078c2f286b90d5a013c334473d82d205ac0b6816717960d542b1473b81c605a40b3873b0e7a074c7be473d83be1cee0b38169217e37da399c1690e651ce628884a48e673fec7f88e5f045610e44574729812a396c21c8fcc84e3109461b827118e221e443888750d0a4e02393c16902d60df485946f9a196433c29286f9029d1c161a78dda8e0704148ee46fd8a16129237cd135178d) (q (ReplayFast.packedGroup 6 0x30c5c587d5040a1ce413f84eb1bda2a7c1ad828108221bf43c686010f7513ae13f87391bda08140618b8b153e0bfc59b427f8e720814061827f101e09c4312841109d61e343d685430982134426687c1169909fe0618b8b0fb615dc4dd420592c6081439c8762840b030c39c880f04e218944cb820504fe150c3e8872d0f7e253a102c0c304e22e2c38f880f06fe1f140168625133e09fc102854284ff13043e08b3a840b18043e787d121a61cb464a864d0c921da413b827f0ba625d449c807d04091ce639c87c301862e2c3ea42a7854e027c07d47398f861ce40618b8b0fbe4d6454f47df85fe264a3e1c9630e72265c28487c28c13261417d897484f709ec30486fc8fb710443ecc2ff13211f5617f89608fa70d6c13d920a8f934e644cf47c586fe027c04d80d307251f0e54f89a08f7f18143df47c1879610aa3dfc27d0c991eee3d68543099a2d6a3dcc601156515de2bb878c8f6b433433d801884af46b412b46f996ee1be23d8c6251aa51eae01c80370b7e3dc23d0c627082d1dae31388d08deb0f2c3d083cb0a5a354c37a91f70ed51ea62f585bd0c65024604886c7048d1c6e09e8dbe885b1b3c38d402d834e04541c9842d00591e9e2c892a88dd714bc37546f587964402215c52d08ca118c8e4842b0b8a1bd23d2c5eb021d12262449022817b13a427380bc85b32afc09f82d88ab315742ac47a39bfa04dc6e5479ba02e1e64849863d21351e6631c864321291e1e0a491208f0717b4638478182fe3364872476b8be218ca33fd1ad23f619fc79486bc8ed30d144cf476788060fdc70341a38c5a068a3b1d34d13422a7c4b1475f88e22a7a39ac67924521cd220cc419007610823aec2a50d320dd491592228eb747048af47578dc622b23a2c18d0cf6177c676473d8a0e266239dd2830485122677c848920051ce6383880e8e6700ec91745638292484219ec33d0ac51cc62ca83ba8e53147c3984727a3ee12fa08fc11f022e004a17ac2e305e919f666c823e85eb0a9417a46158c2a183c00c44078cfa101a390c6a705990afe00282be80bf4b842bf8877207100b608d802d00be02422edc5db0bbe006238ec4d1099a2d4a38ac2ff060a2b9a063c0f7018d1c2610a82468e03133459f46fb82ea2d5a378c0f323511bbe28489ae8dc7184c3068018893f19e463f41078a66041c38081730c2a19ec24f469d8ac2439a17ec6bf0d3a0bf4362469781b2255a344c50b0a8243e43c8467d83d64a42334c231046a0ce22adc50f266d094632986870f8a094227dc4fb24b911fe23f927884a309442ad466584a21c8232dc21302d517fe60d91d5223917e6003845c8b4b45644c6428d8a261364247412785fe2af2065c0cb0f3e049a034c28d00d1161e1a28ac88b0305d44db45778f5a13342a14573959a4e44189456d8a66041a2b3c707263a041a23fc00b08fd041e3808689020d15961af8281218a314a163c281058e10422b1c28106b645522a2c6391ff10b7e1b586cb028a433c86582df0ef914461528d4489fb0f6427dc01108fd13de163916c89eb1d3c40e8bc71b261a040828acc89e70db42c344eb86820a043f6449f831a32421cbc39700310e16260838489371a6456644998dd213a425d44978d2a1a2c00c448b842e05aa21fd29502d50e5e23c8cce872b0d6c131c60105021292128c26304a2217a1c9c531005a0562128c251099a21521c2c4f318e10c561e586f10dde1894340849886230a9408282ee84a3098c42f84f504c6217c128851d0d960e5c1ca83150622056c422431584c6217c128851d0936127c4134311887e209a128c31510b6098c42f839707260e54434852f09d6209c0a2851f062221141b98251070a219438587010f62351c2538d74870b21a418a885b0a5e0c44422825104c6217c27588270a3e125a128c26310be1414285825110c90c46434826310be13dc2a187d70e5e13ac413826310be0054419835d0a3e493c41b8281070a0c4427a848a89ef13ac413831510b6098c42f847108e621444258583015234c427ac50710a913ae0ad8845093f0c5442d80c3171613da24dc6cb0915125e364848b872e0e5421fc1450f610c5618a885480b714cc02d43918a66094218ac31504c6217a18ac3150a42124c13183910726141c21f84971a16340426d840d09162e4a24bc315087e141c290849304c60e4c24b84db1a5611ac2458ba2892f0c5421f85070a420e4c24b848b8a7e0e441cb83930f9a1f3c3db87b3093a04b42454497892e34ac2098b98892f10142048ba288d701949c284bc887f141c29086cb072e0e543d84315862a098c1cb839310be21a4413851b09fe1f343db849d020a0e8606187dc862b098c1cb8395028a148c085846b0f7e1cac3ab814f062a1f0c283885e84c7098c0af884484c705741d08263091e10fa131c2630a2621421d0c4c109aa0e84413443f90d2098c42884f505a61e241828015087e21943a08711105e229221fc01506160bfc20884ea874313f442d433b876a0ecc004938484c7098c286833b0982144427a433b885e126c27a4263872213ec3658395072e13d429281450f821eac131843f0bee0e8440e92cd092e1e2424f88650a2a0d741c2833b25ad098e131846f1095127e1cb8395093d144627e84d5121913f6291846b22964e4a27dc86909f60a041438837249e) (ReplayFast.packedGroup 6 0x4c544ab8697020a26340d4831f13822b3434a8941165a25f2065d237019511ee23d8c948b4314244c6810908e2168238ac66b1772247a335c36b1035132e26689b6866f0d9c40d40e781ce0cdc0dc42ef8a164eca127c3090cd500a6014824f05de132c0608b8b0bf503e6366837504220a3c1a981b90f0e03e2177c24f05de265a2fdc2ff1311132e177919688db1c4c44b42ef82b6093c177818913690bbe12789250052093c14a80c526b211b426584730e2a189417785fa8e2b35044688105021213049428b1a899711b49ac851d0a821f348679159131111b628e87850f9a05d44d6417182e208b21d6c64d15c9093e1d6824f005203042654185830a082a1d6c4710052093c1d6846d01822e2c3ef80c11716142428e835f0a821f5c39782ff0b8b4ed44a6446d86f603048ad811b022a2e2c2848211051e0924013921d0c4a439423680c117160844147837b22b6045408d8027243a439438a43ad88e2093c0ad89a10052093c2e2815b01822e2c284851d0a821f443968985075a1894381899f0e4e181417789950e5209dc149864f0bae24e2394c37b0182056c1cd92eb065a0c7c1c982fb12ea19e494a472782b6253a381c689129d17161bd80c102b6092431284711716142438189a088db3fe423680e50106171238ec08301c91c0e1d689848e030bfc4a646fd86be4ed234ac38d0f0919de1ba91928b0f0a4c0d4808325f5093e12791968acf25343c889908a870d044964285929e0a1449c42ef818a354a127c24f00520a54177836f0a8512fe48f8301122d0bbe0c4850905de0dbc25f832d143e147c5ed87cd219e34f48ac89908a87287c49642ef93924d049ae85c8849f00a40c48295049e24bc28e8471159229fc23d80691231093e0c4851f0a860bbc86791590ace1e14127895c8acf093c4a645438a3e06241b7821100d212fc2c38982897f147c98a82ef8f9a2f6a155c0c7124d09fe3e690cf0ced081644b84e709d2433433c834d05361d5c39f8695064a1af439a85c1097d05964bc82fb131100a60148967040a06240b28029136905960b28507005226b20b2c369040a056c01481650c4e09fc85c416586d200a455d8a9f104211cc3aa87ad0dfa147c1b38151029e14fc05482aa805311c40b280290a8608120b2c205031200a40b2815b09ae142417785410a3a24ba177c7cd219624bc28e8369062900a610281890ace142428f85410f9a433c014867f06da142428f85410f9a0bbc37cc2a51a7a25c233fc51f0cef45644b045678a12147c2a087cd219e05941b38729029e02a408284d725090aae08284c125090596155820502ca150e0ad891a855708140b2818912e205942a185090a3e15043e690cf0555150e284851f0a821f348658bc70d02433c6c98105040a00a40b28acd05df147c4b7858712bd0aae6cb896082cb08140c481650a122a7c38e4165840a0aac0b2818902b624ba155c2ab040a062428481650b910aae102818902b6159c177820500521a640c4850906ce4d5c1558729020a0a740548acd24622ddc33f8dde85df0814177815b0312159a177c205071a0aae102836d0d3214249ab810524622b341b387290152147c0148189153e272417782ab065a0c742a187cf21a61e4433b8587151119de3938b7700e2009c94e823f0302004a2e4d3b71325159e2b3892e89771724681447b868a247220cc5430fa21cb43df8918817b180430289dc805300a420c8509017a1c743af84d1099a2b3a05ec471040a106405e897102b6150c3e690cf0a1224bc28f8367276e1ca40a780a9020a264c34c9341053a0bc45bb8726817b02f40b2c509153d02f60ad85430f9a14240b2829d0ace02f41b586f90ced0596389834d0f9602f62848567276e2582014c029040a1c4c26b83cb083202f423d80fd08e23c6406b813b1c4900a610284190796135c389907d07b6124c05e847b01fa034c06b80db1e3a3a0c7168421204a00a40b285e3097519de28e85410f9a433c29692e51562364c27c87028acf142454f891a89774eac7fa4419831208168cb8567040a17ec10285670832030c25d84d708f512ee5c584bb08e60bfc58d44bb879647dc25d4567885e19da12bd1fb04ad0b063228798857f0b0415f44ff8a66159a261c4c309fd114e1b684528977135c25d446b881211aa145c21105150e9e3fb83a681930dd4064417786ea05da34fc1fd0d3d0f1e38383c684431b2411045a9871a16a2111c5eb044506e61a781b883971c1c0e546fd969a1bd631384cd275117ee23989a28b8b0c1417f8ade8933030c23dcd530dea171402743858a3e20743a787cf178e4b346c98d570a7e1a04312810501520e1220cc205083219dc2398b388833081424c85fb00ce495c2388ac313e62d1c1b387010df9019e29683cb09ae4cd434884bb19e24724027847b1f6a019c31485db0832181e05d80128bf7135c10286070bf6203a393c52d0e4d1bf698290b901521ec224cc4990c0e081233bc471040902f64568897017a46cc86c460788e22b0c5a3851d157620843d68175167d17ee06187c0893308143838273063611cc2388b390396135c24c41cb8cee072a128c5fb0c0e0942326c601266d192628489668aef27244a3895d1326260c6c2817f054a0d3c88544eb928e257424f899284ff13344fd427b86b609ea102d197040a))) (q (ReplayFast.packedGroup 6 0x433c9c9892c817b032c0068029017a05bc4cd85090a36131c29f87cd0f6e07049818985021a1c1c45f851913310706284827e82df465c05ec15b001a05bc06581c1017a1c2c263837308e21cfc90c88ad04ee139c2fb856b0c4a29ca106c349024a20e4152827b253d02f6006861f06e61c3c39f8295041a02f4238909e841b345417a41c1801a00a41064171818a0a4c0d492de82df032c0068509005209440ad82d51336146c263853f08e2030c3ee816f0e0e44220b7c7cf129e18144ba83430fa21cb43b98963041e09f43df860902e2193c11686250ba605bc65991b50382038c10342518a7209440b042d58a12266c13fc51b098e14fc3e790d30f910946065800d0a1200a41b9820d0a36131c29f82510e16442468386251a2a09fc19b8471083109fe13f891a84f70a743e542518a1200a4006820d0a360de440d8337061a4bdc1cd420d8a664bfc128418d92321e4449640cb831a083413d800d0052465c4c283a101960a641be4231846216fa065c37f028e1b3c16a82110182032a16ac34f0e3e0e740bf82d4873b26141bec30112710d5606d87dc85ab3624100427b853600341b9834f071e1c3c00642518b4224a2106c18d001a00a41288509133609ec28d84c704220df4147853f0f9e434c4c293b71242051c06087dd04d6083403692ab06a909ee284899b0a36131c13d853f0f9a1f3c3db90d3130a04341068707117e1a046e782fb15d9094616a818d001a0a6c136802904a20bd40ad83798a12131c28d853f0f9e434c23d42f58a12131c28d853f0f9a433c19b867e84a316840d2c15b1251063600686cf0a720694152818d00d217340b0418d84a20694014899b001a04a428484c70a3614fc3e790d3054a0d3c0c680b7133e180488586d8831b142413d40b782fe1b3c1a78ca104260de415281471a5a06340c580b702d632cc17a87dc87372b244b741a5834a0b56927800c834b003428481a50a36131c29f87cf21a6094413d9303041909ee490833712c5094607c800c834b003401481a4841b25d497c899e834b266c07cc34b05361c3c3e5400d801a08343ef8029041a00340d285091386146c263853f0f9a1f3c3eb90cf21a61cbc9c9892f12ba1e443e989c912e21b3407c82a506a2328410b8309128e19e421f8bbc834b1f7c07c89c30a12146c26381a483730d3c10888fd0b99069616a821f061213ac29f83090f9e434c158821f0aed03e61828982801b083412880f9001a14242638bad0fae1cbc1cf868506be171428484c7175a1f5c397835f276a0a9428484c7073e1a0433581b904f61b341a88679252a24644a481a50916328213dc509098e0e7c340851d1e6611c456483090d12188450b425181f20834014851d073a0d7c9da8956824f255c13d89c081f3083401480f9024e1424263839f0d0a2eb43e690cb06be42e431281b912c20844147839b0e2906e6284864c824f1474284847117b63fe454f87cd0c4a049c867828f1052169449440f98a82003410680290a1206e42638bad0f9a432c152834f06122aec33c849f0ede4a5407c893283731b340dc851d1576094441041b98612127c511828f0372288a2a0c20d005215041af851d0a1216c4263866b073e2eb485c86850fae189439786dd0b3e11c454f89f110522b0236ec277053245b41848a428b6314742cf82ff165d150610680290b62150232dc65b034916c62d886dd05321c9e18489448dbb1424263835f21721894335864d06121b7498f896e8dbb245c4148a268c9b131c3d045b18a3a167a2a0c51d0a82167e1a08ac88a8314242388a9f06122b6453483ad8422167a1cec78d04a31eb45ed400d841a00a41288305001a1424263839f0d0a0eb41ce833f12950e76284835f217218941cf86810a3a454c1848277050e142453c8a0908e22a7c1ce8a70875b0d7c28484c7217218941cf8685061225cc49a931f08e22a7c4af400d860a0d7c28e850908e22a7c5ed8ff9156a1f343eb8625018a433c39793b515060034108828f15c60e6c8ac89e284a30834284802904a2131c1cf8bad0d021a143e790d3060a0eb42a08471153e0c2455b8621146915062848bad0f9e434c326425188e214742848b0b0a823fe42d887cf21a60c144678b0906820bfc36f82510db917be65085ef22323362381c4391b591a5e34287bc8d132a7c53b45c994de19e46654587a0621f32106c20d0b0e26822d9c6cd069e051c1bb82a5194234b410986791a4e4a54028816b2445161e284802902b628044e184c7125e206c19b85c9061a25c4564829526822722162c2952681083628480290a72147416281611336131c29f87cd21962ee44c285090a3a131c0a3837708e22a7c4b180c10d12253c3818605133e1b341068351054a32840bb922d042e162412d420d8a7e1f3c3b98975041a0a4c142c30712710836106839b0b3e1894142856a841b083410b825b02e2161c31081a900fa26542d9820882e3253c1a18939050a05c2344c4710a122a7c4b1851d04920034312899f18d20c3456442c58a3a14240ad82c5098e14fc3e690cb0e2a142428e84c70a7e1f3c869866b08e22a7c48d8295018a1a5c48c8689268224b234bc069001a11ee23d892c8d2b0a6c9a042c582b61474284892908e22f6c54f8ab10f9a1f3c4b58681219e432c869836f052a2dd46c99159058a) (q (ReplayFast.packedGroup 6 0x74c28e80c30a6a4994312819d10420e2c4dd42ef801a030c29a92650c4a0bbc4ad82c712b90bbe1ad87d30f12432c0ce82ef13910ede2858980871b3ccc9a69152817b10d405e42b382ea2b5a12cc517112d08b61c684708443083c30186c9045a0acc1108258845b1b2496182b50fe208b20f1c1e3054f0a9c3b38364854f0fc41fe83ff1c15081670f8fd707d638520f1d3a11c3905fe02283b680f701fc03d8012820703ac8c840cb8196056c0bf810303c6032c2d98a4a82ff040c0f1817f053219e466c82a68197040c0b0829b08f6078c4508483040a063439f8357131e0c044e98a6d14c6032c533448385360d4c0bf838f15563f2c193867521ca1b8c06e90e123d10a9e8728553054e311a23dc1030d2a05820f1c1e308e109be062814304dd11e626b849888e311c44ce4451829a05821e3c0a3121102e605c92ea84eb158c0db41a78186069a136c0c50a5a11e212cc27d1f8d04a628b82748207040c0ad8128841b0dec06081470a6a2ec421284510859040e4ac892b02520834081829506de1c4c39f4103820609b459a89c70a4a263c6cb87530eaa1de4410896d04fa083c31386f305b609621c6c38d151d09b6094836d041a0a941a682c90b91083609481e38e262a3a081c12900b604a4106847b06e61c2c1a886cd2582040c88486290dce0b241e3873f2476038c85e859d03c6250a106c47b06a20a94094870b275a09ec136820d052a4d445668ea30022002492a41298252267223dc1290e9a2672094c12908f511e62128e470a0611e40a14275a7060566061853524ca095c3114129909a05644d88517025204660608b8b0a6a2ec421284670232044c31181b724ba498488683b104b504a642681591362145c094821d86ee030c29a81a7084a119c08c81130c4606dc12b9250811b1b3428b8147043a0a941a883770186069c13a846702261f9c046910d23220b321d0c4250741114628184af0c4510b629a8147084a030c0d385030de247da1d0c5630a5a391c311825707aa0e82120c52f0a2e1b3421292650c46158c15e83d5036e11445cd8253048211e463d842c887f14cc0629288874306dc928415992b211ec1d08377090610bc366843f018211c41a882a50cf217bc376873509ce056221fc33f12da271c2b28521087d0e862418a0508e20a944e3892b07424ed41ba8b16890721ec23dc2ff131d04a60948471860a25fa21fc275137d106605f8012874325b46bc85650a4a24aa1cdc2150be90e66109929c872b0e242334391a52a03ea1bec28f21d10de62698d6886cb412484383f91c3d0cf69ba87230b690c3638684d50d2212da17bc70d25b90ade34882b685930a7450f400d861a0032128c15b001b4d64128800d00520b220e9c1d305ee003417f899685ef0034128898883a70594128824f001a00a41b9870f02b61cfc0928ded01c60a7414a86ff067a0bdc05b8dd91e7a1f340e990cf139e0b5c51e433d96460c0452d416584a200340b2430d84a200340ad85fb132d0bde086810b13d90b264d784c7124a4edc4c44251849e094498182c885eb25e407b89ac859309441648129049d0b26128824f001a00a44d7892512f20c144cb82c90a0a0e42164c979060a265c38583372212259a128c24f0d9e00340148ded059226bc05b87cd0f9e1f5c86790d30e5e26cc4cb9393124a051c1bc80d90822254c3cf896682d30a940a382510e0a0854693867302d10b266f68029001a26bc05b87cf21a6093c00689b301b203e44a9424f849e00344da424f861a093c0068029059200344c482d5898e14741b2868505aa137c48342c9867a2d02127c2f5098e0c3417b800d05920ddc1278351054a265c9ac87350ef60e7a127c00d26b2131c05b87cd2196265c1cf86811576093c310896685930df41648925132e042c6a083090c4e1744288864886fb265c1bcc30512f10c360ad800d00520c341bc800d098e14741be84df0a0e0e5416a89ec872b0444590437d8cd602dc2c389ec86f314744fe8b2322b2433c3e686fa861b0bdc006830d26b20b22186c00d00521bbc4fe934116ae0a54266876b15a50bde6f68029001a0bdc1bc80b70f9e131c1be89b321a60c344cb437d82b60bda1bccb5d02b62d041af8305058e13dc9d98aff15a609dc55280e7067b0bfc591430d86be13dc99b863921710bde6f6800d05920bd60068029135d0b565dc810d0d2d0b264da866b124909fe89c8399097616120f6c2950e7d06361b9829b0e7d05be1a5829b0f95049e086810b13d1032e3428482817b0d3c0a38377054a475c94a82cb1a5a349c15f80510cb502de28d8554801b02f40068509005202dc06587072212345438081270a36131c29f87d70e5e1f4c3ea412785fe2632065c0b7017a003428480291e66049c28d84c70a7e1f343e790cf21a64e4c0c682ff0ace1a4c659863102de032a093c12712d60bfc652898c82df0d6c140915281974dac4a440b7817a003405b83830a7213fc1bf8160816f02f4006802905aa270428d816f069e1b3c18480cb06fe0bfc4c88945054a02dc12883990d26349c74b82c90ce607b4659416f8a1205bc2388ca504fd0b5605e834105aa146c56442d58052003405e924f12d614241ca427f92de0cf44c04251828e1c1405b8cd883830d3c650416f93220bdc4c040cb8a12146c263853f0f9a) (ReplayFast.packedGroup 6 0x24b41a38603124e1334024417b803e24ba083c00d020e007c8cb4015a1a200520abc2a5052a0dbc1a48313159a06d40d9811703b605360db8080822703142c140b3854a19dc00282ca813b4dd419e87230b5617a200fc01f001901ee1f49078803f0ac401482ef22120ac4014809d09ca0a94177842f06f6053412580c100f603840718217176214d49d2862b0c46097412d88112266007c1d883db0d1a01442ed857b031e101c059817b02260252059c7590ec24a5c89280b307523aea089cea51f92379c03b8f9c80f70ac4014837b013a0304152926f09ca2ec429a8623022620440db821700f5051e9168166823b1adc167411b8a6a188a04ec2b100520d44158802905de055c29c8293013a178c2ee811b09b6051c35f86a5023a06140f88ea1059d061615480c106f609ac18f8bb122be0b3208ec2b10052030408e41478bc20ac41c78028823b0284170411b8bc20ac401490cd071902760ab82b1005214e417783770526030412c934d06f6051c05e8115013a1b1435e84c10d0204741cf87de813b0a4c05e82590cf619cc0e7811b035a06f435280190d86136c04181ab0da61c74105809d058609e208dc20904060374041936c822b03041bd915b023604541c981b7042d02f603e8184816b02f405a4157856200a41a882ef056200a41cd8bb1031a055c34d915f0715055e0ab80c10c46160c25482fc831b1b1435e84ab031a1a6c0c9439b856200a433d838f8ce60e360a193a487173bb41674193a2be064a177c2b100524a2c158802902b614e438b86cd05dd0dde1a48d7c86a303041bd8147051e08441a78829014631dc24a41cf839e49b218ac28f04220d3c3fa42ef8a2e083608c820c85c30a4c2bc4217842e4a020c6c5610aba1a920b5c2e11ba500a6014816b026a00340838255001a05ac01681350052041c0c684c704821e84497418d801a041c12080b70f9e434c0c6825085731b3c29992a684ab4d3419b4029826a05ac01482b905de09540c689c309961e82177c3c700190ae6016816b005224a4006851f020e255c4e080d9102a1eb42c0418d8e1e06320a8d0d3070900a615c816b026a0bbc01484cd09a22692014c36700520624260851f0b0602a40a8875510420c549ae42ef85de142c014818906ce0bac6f080a9020a391c31284170a164edc24d899285df062401482ef06ce147c26684d106a220843aa8151015207942c18b5086a3041c9678b6885df00a417580a903ca391c9a68625082e2722175c3670a3e054498287550a0e208496789bc858f4d349db8990857305ac09a802d031200a40838241125e0ace3d084cd124d09c6283892684ab142c4e042519232036449642418a16141c4ff421d8c4e10a2109c0a30485079629686cd0a2e09041d041d38a5a4b4a0d3c63f0c8a09520b4c50712d104d64af802d02d6094408381a7123604d42668968826b04d4285851f0a7e05a43e6836d0df104d628f8adb026a433c16b84f31581069e128810706920dcc0c4870f071e0a7413f81d302d101ee03d80e482d700b48cb4169923625bc3f2896082cb234468c9304826b1f34159408d8a161182016c08d005a056c4b141078a2e11b2016c15b005a02344ba40bd827204cc76e40b59bb204bc6e3402d816a0234006853701864994316837f034e1094231806f057a1b3c05e834f0146084c0b4802d271610b434d81070e8a13a48af82b90e42155c129402da19a1ed401640bd801a02bc0ad80bd023b267c4a789991336036487c84c2817b003429b80c324ca18b41bf81a7084a118c03782bd02b602f4866811509521ed412981b7023a1a8409a412998ee185205ac08d02b6093c094899f0a16268455d88210f5a02d405b899a816b268428e80b50a7613344cc40b588e611e44ca408d811a257c0468165016a02bc046816b06b626044be934d06820a04447416b811a030c2c1898112f625dc20884cd05d502d6127808d03ca260c05a897d05aa05ac4b941e586b60794061853524ca26044c1897d0c4a142c33641e586b614c4061858324ca26044c189770c4a142c26890b8816b145c366853101860e82046c00d016a08744b5851b098e09c4046896f05fe07944b087cf02d2434c06c894884e308744b5897105aa05ac4b0421d89ca1f520b5c377018614d40ac8623043a069c93285c70116044c9c58633036e17cc227929d076205aa0e9c4c7099a2b5209ac29f01ca0f04167402d8a62030c31183d30c2a00b208ec103089e1644360408d8a2e0d4429b837f0d9e051c0619265085a04d46ed8747011902f629b837f0186188c0d385830ccd02d605e80b506a21c1c305800c816b074c13882c705de142c0b4835b0502047425286610bee028c29b837f0d9e030c21281a7073210b41cd862308ce3b9405284e9011649741d782b904a602d432f42ef8a160dfc1ad8281023a129433085f7005b028c06180a500590b1e0b487d884e3074c138835b05020bbc28582c7071a146c9d9895685df270428d84c707190b1e26693b312a909c61388691219a14dc1bf80c3034e18b431482530c461ed425482c70bc21b02163c37f034e046c08a81b7018609c431686290f6a160c1c1829f01ca0f0433182ce817b02f4094800c817b0bbc16389c90a160e2c4e180b705fe1f3c05e8992871713943ef421384264a02163c2c706b6))))) (q (q (q (ReplayFast.packedGroup 6 0x112c343800110064a94197400d801a4ad2116c00d0459032e00680ca85df003450242eb801a4afa170c00d22810b5e006835885ab003453a42c9801a277a163c00d08e90b1600689c4858700344c742b3801a26fa155c00d16d50aa6006892a854f00344f74297801a279213cc00d13ed09c60068b0684b700345864259801a276a12ac00d152d09460068a24849f00344e94241801a29aa10bc00d12b10836006899c83ff00344e341f3801a26c20f8c00d12fd07b600689b883cb003453641e3801a250a0edc00d14b9074e0068a52837300344b641b5801a2b1a0d2c00d140506760068b6c831b1494248417b9e0a3c541f08f0e82eb3e0c02285fe82df16447d74169876a4ab401d8daa82cb14543888550826b1b4436980188233177c38682a10ada0dcc08c81350602261209ac3090233178c38682a1126e177c2b683730bc60bfc49c411585fe28f2016c5150059044e03283d8820f116425040d98b2e07f42f240c7801a269a05bd2b324c902360518c1a80b7078c0e9805b06ca0fd4829405b88024dea024c5290a0500b638881f28053180c3008a92803f08441a781b90d8e08fa006c01f005a00344ba802902b62472014c02d00920edc02d89830cd625f413c80b6801b00b40248981076e016c4c1800d00520d7c08384f72766247413b8289129603149d2853506f624d405182110c5e188c170871d01ca358408a83d8809300b4024897502b600b4024897504f22474046897d016f016c016898306d6003410b8164811b00a414a802d00b6260c16a934112e501260168029001a09644a585170d9a016c4c1835f276a1e24062820d219e432c48e819d16f61894723897c805b00b426884cd001a00a402484c70995012608989a4805b023428e80b7005a003401480c701b2056c4968241068a012429f85f70f9e0464869825081b300b404680b701b2031e0638029026a0b54006829506de145c36681a50e260b24308817a826b056c48f40c7801a145c01486cd060a083449040b7805a0234063934d276e19ac05b898c818f00a48db836f069a0a54988408d805a016c17d8992805b0234063802d02b60aac4964119814607fa016c08d005a031c01482950a3a1e143e6934d0a7d031e06c808d80520b1404640b786d60594006408d811a00a48cb9339060a266a046c029058a003428b80290232016c0f683050e7900b6016805b0052023416289a0811b023402d8029001a09644ae83430a2e1b3414391bb041a24ba016c05b137a031c4e440298052056c05b8029005a0c144b140d9860a036205bc02902b6016c12780b706d21474014802d274a18940ce88210f5a05d40f840b78052056c02d802904b62682014c029123602dc0148271056502de014805b125d00a601480b702d20dac09a800d12d225ac2668164826b05a440d40b78052016c4b84029816e05bc014818d0a1604d44bd418d818e142c33586d5136e189c54f87a1070a350423984c121a6041408489a50bce06320b7c0b70052016c4c180c7137902de0b78367016e076c0da89bb269a04d20dac52d001a06d4212805b0d9a145c0f28563015202ec0db82eb0026443426684d1076226920edc6f5136d05be02d89c900b60d9c006808d26ba0cdc98289c30152079209ac4cd0f4102de0858500811b076c02dc0b702de00b409a805b0052023412a89e708221e2c86983aa811b016c0b7813500520954140816f1302023413cc4cd12f50956057800c80b705bc02d802912e905be182800d00b602bc06cc99f018e266202dc05b016f10fc006405b816e016c00640b7805202dc0168135076e247419b818912f902de05b81890e1e345417d898c816f056c12a850b016e0954285870f098e1f3c86980d904f2246c4a493b702de258213cc7cf21a61c3c19b8251052e05bc25f425592de056c12a892c80c301840914185828a0612136c0d70155075631281d484d3002488940f781ee266212dc30500590966051861706a60df210bc50712f507b60f6866b060a24820f8c305133107b618289a083b7141c4de419181361062083c3410a16147c27b81070a8a06420e9c4c1054d073e0028668831f0d740c741bd813e0c520dac0bf03a500a615880288137026c1cc4091865a02420d6c58d04d106ae02c8094834f069c732822915d1069e7dd87432041064e3018b60820f142c083418f86d60d9c565418d9322302c4c5418585460c6464c417b818a09b40e98333243905de3dc8aa8820f069c27b401f856200a4083853900d2007c0b04107820e00320abc4270bb5041e00f8539020e05820a8c35f2765041e1588029020e0dbc38781ec820f041c0bd815102ae4d344ab866b12b9055e0a8817b0a3e041c0ab934d1392036440a87ad02ea02dc5b2415782a205ec083851f056200a41b7934d052a055c27a878521a61f3406c8b630a7d055e1b5934d1036055c06c83470c06202c0249241099a2ca20abcb63058d05460bd815112ba147c158802906de055c1528d3d0f9a05d44aa4157820e4d342c5895482a343340bd82b10052041c0a881570a3e05dc06c880b102a433c3d682d702ea2caa0bbcb69058d054686682b1005205440abc1770d32061400c86d302ad054608382b100524d340c6815101b1063616384cd09a2044c5a84185869219ec3ae417b803e05ec48c801f020e) (ReplayFast.packedGroup 6 0xfcc78f404382be010c0ad80f7023202cc34086930d3202741388b6704b5046614b8307049d03de0ad82a902e24b640ff40c9a04e18dc81440c38a2a032a059c04302be07c40af80b305220272060cc0b03d901262898425009102e605c89d514bd02e63018601141d02ce0af804303e202cc0d4809c81670dd414a8bcf04ca0ee204ec30703c5010e14a8069069221840af80c3013a0c4c56680c90086099405992b10d66078c0df85a88087027418981b302b6030c2b98acd052a0a941a483750172047c337804301020c6204ec29510c201a404e82e90182085a059c1a903660a941658bdf01650276061815f02b60a5443082a506920dd484080eb01ee1a6435391af17fe310c165806f04d617cc35786ad00a2168c04e40f7852a0a940ad80c324be1a648d740c386920a5443082a50e420d2415282cd1e460a541ba8313036621ac0a3409d883e0272060c0c102be056c154815f0e1e07fc27a90d30c060cb2060cacd02be032c0ad81a501821c3c0ce40c18d020dac5e388210d321d545bd82aa816f006c14f40a581ee25d2048c305132901ce1d98f7902a501b603988d31c260f7470d40018b720002027c15d003d013617d82c2803f056c106804d042e013c00f835b00d9007e00f81b880db180c0ad801f009a06d418f84a4809b013406580a5003e06e41ad8262809b056c106804f0682007c0dc828122621e2c86980c30a6a01340f685f719a9007e04881ff009e029405b801f01820d7c0f982ad0512078c17f828b0585007e5d8837b00360844338806d0136028c00f830503e102de10b80a50122030402781ff06be1bf49d9878909ba331c8658535016d02960ad820c8123056c652820d05fe0b0a027c0cb0589013600d80a30c46039477284090425008e29484d502c9006e052809102ba0a64147829b04ee008c00d8939127a24cc4a2891706ce0ab200dc02300360294048815d01b6038414c828f053609dc1848963132e267c4908367028a14a4027870d054201343728985024a266c4cc819b021239245bd852308ee3cec3a784310af9013e0b689a0809b13543868273009a1a440d183771f5e013c92685990d75008e048871101220a6414d802312721d04325402381221454011835301221454374866102ba0a6c052828f0e8204644908303123904661848963132e25d44cd899906ce1232011c52709aa154200dc0a505320a6c00d8155132d006e14c828f0036008c18489328047006c147829b12c5006e048801b0a9e08d411c80a502ba038c0708299053609dc08c81590046267a0b6c62706d218046a084290216175c4ca818d1335008e38689391242268431383690c024b3c1ac8d410852207c18785d70baa008c831415987024ac4400843d027a04fc6dd8dbf086e36a208cc71106b60ab4393401b846a08e4052809102ba0a64147829b04ee006c08c8155061224cc1ad82ad12890556184893c823302440ae8235053608e400d80a501c60a644cf8939023213644ca8075132e18042378e208233029414d899701c60294400809101b62dfc0aa815d046a0a6c11c801b01c20a3c13b843d132a267c30084231ad2174c08c8343043a2b120aac3db0d06016a094c11b07ce389a025c04b1c960df208dc20500f60ff41f28e1880f710041ff807a814b024428980db01c20a64147912d186e44740468b9b046608ec307825704a622242128529014a0ca4386856c814b171c09a8513088205b432c865d0672098435e409185320a6c1c2838b014a076c14d8aa1045a0d3c06d811b079a02441bf8155046604a20aac29b154202940ed80db02360f3c04d822d01220dfc0e78355069e03849e08247020608c2048c0a503b6036c08d83cf079a0a3c14c93a50b06109404d829b154208b41a780cb01c21c5c0ac91ad23f618cc92893c1012204d410a8d2d09d20ec444484050382091c0aa80130d4a03d495886ba814b076c116834f01b60384147829b05a2058429a93a50c46171c05281590e1218ca052c1db053608b40b093a501b614d431185c701360af41bf835527160e4c86687b50c2a02920edc299051e0a6c0658277041a0c24128824103b60d6c663860105b50e2e13c8309049d0e1614d845086170d041854205840a3f5c20183ed20dd0df61f482c686ef0c6c6ad433d9072474202fc33d00be15fc4804365894e10145eb43598a4a43b21a8c10b13350d366dd8dbf07e6370a08ac11506120c045894115822a29221a1c4c51331073e36381ce843b2d2c10e89f486172234185433d80be0cf41fa83dd1c310cf670583e920790cde1a9860d0e110b5626a90cd056e1a4436186bf0b26094a12ac0270f4d06d60da825505020b520dac27d050e06d2199cf790e75085e199891902ba085a0c6c4d303190cce10b833302be253a199c33312ba0cdc29282170e823ccc2b282ff12922534288830912610cde182894a8667085c295870d10261c02196c3470dbe0c7e28781ec863b0a540dc431986de0d24152814705950c562128529225a095c23341938a263dea0b5c16b027e04f46db407380e6234c1f483f5208905de0bb86050325074e4a986031365061e0c38396813b02741048de903a5098e16281f30372331c13142c185821e6c31f864721610bf618e8faa8427028c109844e85b712941204213a506084a000c2db0ca6)) (q (ReplayFast.packedGroup 6 0x3b84022824709ae0082123c09501ca190439b8f88848b06b47c382451bba061c04a4245835a3e1c04a81e9036a3dfc7c084bd0b3619047c44241886e393409c81331dc2485479242318f5e08c20d6c6b91f1d00ae287802b0caa06b211fc15f03c508f670f84391b5d08e61ec805e845b1e249a74219a0e2065c825420d843205520f6c5c72715078e06582c50036078c301821683cb478416741e38036085c11f823d0496007c11681e305c20d841b382a704f20a7411c41e3847a07b4287801b04761b7c11f820d053a078c3ba823d0c4a006c11d823f03da143c36f820d003e0a740f2870f2581079640590cb03ca1dd431381fe83cb093c96781e4847f08f40f6850f00360d6c11f423d803e07b4287801b04ee0c7411e82c9003e09643018279094a0b5c65282ee847b006c0f6850f047a0d7411fd3b3042d08f618e820c84770d1c10b42398e1e09fa11ad1a3091d08ce0d581a703660562118c3db058d089e1ed86f684430f6c8b8421d87b60f0a048c3f9012108562eb809084270fec048421187ee0242102c3f5012107a61f9809083b70ffc04841cf899202420e5c3ef0121071e1f6809083830fac04841bd87d202420dac3e7012106ce1f2809083530f8c04841a587c202420cbc3df012106461ee809083170efc0484189880602420c3c401012106161fe809083070d8c0c24181869e19f20b3c70f02cd00060e3800080970fa4025417f803609520b8d2ad0665051e1a38220824304d415d410186120c1417f8a2881770acc0ae8928811716540bf406782020adc0c0852f0e1a13542a8851302e2496434884b70542195c0458121002e019c04891c1017603f40a38371064e0c6c17b8189030609dc12280dd1501060e30f80a7032e060c140827d14f60bec545418384ee085c14381ab08de2b0a0c0c10109aa0b920b5c5b90ca1051e080865709aa0a8438680bb03121a441868c2f02e205ac8e0875b253602940a38f1d1e323c348de817b87e202420b5c171039605aa0b8c10109aa1c3434886be82d704041b8869109aa0c343868c2f06ae195c15080bb0a5e19843ad8551028e14148de8fc3012205c4237816a82e32c0c17d8b2482d740740718a80817702ec080c18902d90326941805e81771c3416a4047899e0242017ca0f1492273c2438a5e801f0b0c17d81f0800b011c2d183bb000a011c3fb9283005e003c2d184bd01ca101403883a7036e112403980bb08b6496a05dc0ef01e6041a03ec47d028501ce160879b02d60322007c0050b46011c1d387f7005e4a0c400800f00e6101425e807108ba02ec00980ef020d01ce20284bd088a117c1608072801f200400280470fee4a0c20285a3097a00bc1d38171001e040422f807d088a0b0416c4101808e01c4303408f895e12c4220400f808e03ac007808f057e04020b8c26705ce1ff20b5c79b0c7619048164115827a04fc90a8dbe820f061c0b5407d81e6117203cc07d00f2004a008c00b00220212039c7a3027e4d9202dc17b027e4d82016c5cf0b86017a013c05b08460242012c0cb0036009c012818100fa00b42ee820a804b041c1e380cb01860d4c01280730e22138a083c0cb0a52430435b8164813f1d0406540258036009c04f802501ca0d4c0b883c70196002404080c300be2ddc6f481150316041c17e8337079a162208ac0fd03061c4401184e3025100961a9802702e20f1c00d80cb013e0574004852902be00e401b803b0f5608fc17e83272182008c0b286ab0d6e20e4136802505e2288408a410786a61b3403980910012002c02f805b08ba041c9874171813e006c0de90e904224b1445940e788de0242013c0cb0a52009c0b2409d826e3d72013c0cb09b2032c29480c306a6009c0ce85510d6e1ba2013c0cb0a5205940658027003606442a78091078e03940b8802d0e82169c07e80e700ca173c04281c3034a11bc17a809c834b39f47638ff11f2e4072073c0e705ea11bc45d41918036009c1908171019614a41e380c30d9a02fc0c880d70e824304011816509b203f435b80910252017c17a845d08de03cc0ca406d80da02420c3c12f026e04cc6e0402781860d4c013819d21fd009e01381198232032a013c23d02e2067406e8187004d068e2de8414830f0044065835301861ba4294855100361d0435b84d509b2017c105812917ce37a40c140278196034c06e8027005a0f5c0c38464833b1c440654129812204a488385d8833716f423241878b7a017a0b8c3c702e2184c1dd417b9c3a04dc6e8417186a6032c1e3929b070105b600f816082cf010c89c90c9097616da0acc1e902b239441138e7482b308941148fa482ab059c167407580ea024203dc42100f6024202fc41d00be02420a9c3a30121051e27484f082530d340948f0508023c22094c3fb07ea3c5208cc74101f9045608a81830232048c4e5810d13a1048e0858109147d046e183830115b904664718ed681cf039c0bd40f796ee0bc4176806f01e2048a006c00d03e1039e0738f1107ba3c22073c3e707e63c0a063c6d70195024606380e7012226a40638741060a25da048c0c70122039e0af8994812303dc4d582ff130e031c0ae86d521ba248c292856512ca0d7c1c189a50122143c4bb93b312a2006c07340f7818e0bfc150898681671ed40c382ca80f7081408d807b0252385a04ecf0d1e32) (q (ReplayFast.packedGroup 6 0x45c0f182a1024a003c08580c101c6375c09f8f6509b24d8c052cf4d01c63d7c1028dd68057003c11f801b03c609dc05e802b028e0514052815d03c6006c0d6861e814b078c0708c1b0149057611f81e30542057417d8984814b051413b800f03c6006c11f80bd0056051c0858493022e00a40b082a1024a03f40528eda82c3148c0c78b7b0eaa20844d08c5312c5056e0de907a828f4e4c1a0815a828b0a4c11f8145050a25d20a2c3090c9505060628c36817b058405e81e3001e08fc00d80a502d2130426c816d0526059c23b836b0d96042c291814514ca1d3c3a887b30e961cac0a0849d035210ec10b8975028e258a0b6c4c1047e02940858a650ea21d2c0a08075127105a624281e282cf08fc4cc4161817a057411f89a105f608fc0f182a11309057611f8974817b003c00d8277272602f40ad402b933e4e4c86782ff060a1e245728a8705421bf4587400f801e045c11f8921060a2472007c117047e248404f82b1022e08fc00d81e302ba0a840b08341042e24bc301835f0a42059c05b891b0386083c629822f103a1dcc869800f066a1b7c015917482cf045c1498309122d058608b892c82bb045c17f891e82b7433c1164147856a4cca08fc1e90426388207cc0f9023e38a470682111c5d047e08f90550312417208fc2130122428a07cc3bd012e04140fd86b30b82000407c811f1c4104b600d80c0823f02448254001823e37d46f280011c69047e10281db20a9045e0ae81e281970e7418482ff126d030e21780e7042a01d47108e1f03424932060c2170c0a074a014c23f003600a44cf40bd867e085a006c2f5001a03f47958f79255a032c05e80b3022e030410b86050a9e4222060c00d030e153c06140bd819600c49568f791e560bd400680c1023e06142a780bc823f00c47bc83b30b46025471081690456085c08bc01b02e1032e07e82f500620ecc2ae80cb01ce3894059812d03963d8484893a720ed03e68449071274e3d7a065cf2b05ea039c84c40c39cfe428c21c9086818308f471740bd9c3a1c0c71440b3827602440c481db1e0a3cac78a406980d2416c84882051c5901a6034905103b6384a034c17b0122389200fc069003e1534402854b02be057406180b3008e249c34c86bf0cc226644dd850509ce13a46c2880b17c626f2059d09120b608140f481911c5a429483e80e301ae037434f90251d9a3a0c7df84370b1e08940ec838680d3007c289936280af0a940fd81f526fe0bb2028ceab1d5205ec756404d80ae400c80882051bf9007e0f1801f009a014406181e3054a13bc27680670d321c5c56683130692114c0d880b30436047c94a86b30179014600f81e3009a030c15284e709d2019c34c8717159a0c4c1a48043022e2ddc25a86b5072237ca026c86102c1000e001816c801f1b2486984e10e31000e02881b9009e0aa400182c3009a07c4084836f01960b14007823b042e078c39f870f03fe49040888d4110160acc3128791018a391c0f9404d80060132028c05103e2032c162800f0476085c3648003058601a40ad82a880d30a8c1078361028a060c99982b30e9e019c6cb81fe80a3078c001815b0552014439f870f03fe0884280405186e607fc192815b05520d240078217041e032c162823b00060b0c16f8226801f0d2c0f1800302b60aa410e800f00d206e4280932103fd003e00780038196000c02181b88007056c16282a906da078c0018217047603040f8834910c20a94113870f1a7a07fa001c15b058a051c0f182a901f207cc300800300a207c41a2835902ce07fa028c34b02b60aa41b6805081f30d2c0ad81e305520db40518321018207c4028c2a51a5a03e469381ff00a2189c1888d408183051c0f1816702b60b1406082a8828f056c16282a903aa07c40a380c183fe4b3c40e90d30181051e0a3821706961c3c13d41d5828e085c1a5827b06da056c15482a5188e1c3c0ff86271a821a9c188414782b60aa41b382c50d920bac1b6834704fa083c0a381f106920a9411390cf0eee34f43be8b7b03fe0acc35181d50dd5051e13e82c505520d9c1758146844f180c3b8880b066a1fa436d4221803e08761618109055107ae28980e101b6306c5cd82bd0c3506b606d80e1062a306a066c68b07964c4c2ed862b218501f6066804900fa0a0a08dc11b14720bec515410391120e947bd40c99d86084475940ab9cd239e41088e7680ef4a0c8cf826904010176104820b17ce032202bc05703b605ec6fc40579bf60244800402180ae3774010813f1f09015e02b80211f0a04dc09e8f2502063b8202bcf7f00ee025402e826d01ae037474a8e4d086e015c1e58f8080af015c118821c80ef124c136405d80423e1402e8f810366025202ec09500423e140bd81851efe11547c34021804201747c081ad1f0e025422f8f7280433a5412281ad1f0e00847bf805d1f0210346ee80ab012a090403b40ab848a01747c0840d1bba06b40f58f8680bb00847bf8095035a0ef402f82210156092c12381ad1f0e01741718f7280bb06b47c389eb0f2645bc2d682451ede01741134247835a3e1c12387e321fa27ac125c0d11c99091e0e181ad154e3e1a110c021035a0ef402f84931efe02547c382211d2a015c63091268443091424981ad1f0e16b40688e4d13d61e4c8b78220804309140d68f870826377409981391e4a) (ReplayFast.packedGroup 6 0x41c06980010f0203f205bc0cd03821ccc05b41c18382071a0e4c1d3039107ae06b817683cb013c19e40a5a42a3c4a015c02b014a00ac0f28e090322385a0f2c02b037a081481d41e38c8e191485141c183c606140e041e383c606cc0bd903c83c741240cb906e8383071c0e08211207105a60b4878883ab0824002820a83a7074c0d9817b1ffd074e80581972001073e04f901e8393403480881912005071e0e39047207606d482941c7838e41b40d29086838f06440f49078832702540c88fa08007064c00140298052000a06fc0df000506e62428002836308d4001407d80fa000a0d6cf2d000506a68c5800280930124001418d831a000a011c023000506862b88002811b0234001416582ca000a0bac1750005063e1e2800283170a3400141898bfe000a0c1c48f000505e6141800282ef44b400141718542000a0b6cb7f000505a6169800282cf0b940014161986e000a0afcb8700050576617800282b7306c00141578a4e000a0a7c4d50005051e2948002828b136400141418a56000a096c70d000504a62a680028243152c001411f8a92000a08ec5130005046e0d080250ab1045e2a38002820b037401341038282000a051c0030a26000421280c5186e462c2de840b02061adc35c84d507b236445f38009181e22cc100919f0bfa028c8c681928203057c00140f988fa094a071c0e301f2388c0f48e3081f3084c102909681c7417c7088187209d03862c885990d81036e7d1813f079103362a78002818716440d740bd80061ac426c82388173447400140b78006153c03d40b3834e10f44a940a583b606cc0bd8e0480eb01d40528d4f03122e7a052c1db030a2ea203ac075174900561ae8015029d027e04f817b0422404a04fd001030a401204ccd270241025e080811a81172f04507402f80ae117c34f80dd000200bc21e90551d02069c7dd90211d9602242c781d9013100be000824300ae025c0bd90071cde3e6475c8089044a022c0009007038607dc7f281370ca23d342dc802e812f0004121904b202a39ec0d580951d8a022404b81c303ee3cbc7f6875900aa093494c409780024054045c04703b2284202bc057043205ec0d9903e80af422482a819120f501162238274805f199c04b402b8056411c70381c7207100ae0158091035241b2015ce15032e3872014c17b040a38e42a78e28803727d40848b14801f1a3c10b40018056045c0078001003609dc10b8929136e0d74182897d013e00a2015c00f000208fc4cd40299382143c30184a4800300a407080008053078c2a680a48003078c02b80e30056009c1bc80db003602dc05e861f014a003c35986ad00523a4c8fb868307aa12bc907805b025a000404b402983c600ac02b80e3004e02943568379003602dc05e861f0a4e003c05984b9020a00a40fa80c101f100a600d861f022e08fc0148045005e039c21e813f1c410116014823f0036030c18489968053006c014402b80ae078c0718527005613e4022808b019a46f2045c01b008a0a4c05b80bd011600a601483090171022e02b81e3005613e4022829301c6006c05b80bd0c3e029404580b38a4e12d4356807a8117115c44480b32146422c31d90a6808b038c06d801b016e02f430f8057014a10ac1e580450166422471481870272428c0458f1a816704dc09e813f1bae3714259927101161b02022c0b7017a04b2015c1e30a4e036c8c583cb000e158c1ea8c7101c6006c05b80bd0c3e019c08e8047023e16548d6829324c2004c02280b3135a039c01580b91c41047e0f180db23160f2c05b80bd0765047603381e300ae036c8c583cb18e2038c05b80bd023a46b41d9411d8eca006c30f829304be22240e480b9214642240c38e28817b078c00d8513084a036c0708145089902de0f18711014b015c0f18527170e02dc28a80e30036187c06080a4816f015c24081e2814b38e409f90aa80eb352c0c38d6480df370c0da8dbc80af13540f1404b9eba08147a5402b80ea085470f400f82ba038c0f180b709b2006c015809f0096187c007810b0926045c05281251072457c1da805700be01bc09481391c1a047c71740578d621adc08e80571dd902de071815703c6051c02580bd0056027c0078117047e006c0ad809f0c3e042c24980b7027e375a05bc09f0c3e049441c816100de46bc05b8d0d004d02de2f18cf9041a02da0b0c83902cd055e0f181470056027c02580bd001e042c249811702ae20e40b0816781be1cc403d41618926045c015800f0216027c05e804b02ae006c30f806f235e05740bc8e2882bb012c05e802b013e003c00d815b805205dc9c98217219e1e2437e41578036187c7ad815d1ec9051e249802b001e042c05e804b039e051c00d809f0c3e055c0ad815d82ee18dc6a0415b82b638a20abc01b0c3e04b484441478676009c2e0938b1e923d6c1028dd281bf136420d404b83c600ac05e809f001e042c08b801b01b6038c070804b01be051660d91ab186d037e26c844f2206009c34e8156809710bc249911d2506012c41c915f03c9012e0e784932506037c8cf8009008a441c0ca811d1eaa374c748818b0095037e04f81451eb6037c7b04145813e05147b180df1ed105160c38dd301be376205ec02b013e006c0f181eb017902960718dd71ebe02940c381bd06763cac7ab40bd803600ac04f861f0926)))) (q (q (ReplayFast.packedGroup 6 0x65c759402f802200040bd81db005e00ac0268db308be18fc707402f836605ec016801101ae3ac4021813d1d1500b60088027005a00bc0bd818501ae3ada017c02d004e004406b80c8805b009c008877f004e004406b8ec903d23ad2008c02d0022071c0088047005a073c0178129221a01e40f1402f81ba00fa008c011007e015406c802d0002037405c8079034e090c10b4011807e00446c88023008e00b4054800102da05740b7853d005d004601f805501b200b40088001039201647ca903b038a16ec7cb843280b300040e4803f00aa0364023802d002206440c981c501c21e7202ac0a90345011e05480550346011a02bc6e124d9011e02a802d00024044823803f0022036404a804700ae41b2023c055007e00b40089047008e3c4c054804280ab00440168001202200fc0cc80a9210e074404d404780aa02a4023819b00aa011c83680012022036404a805783ce2baa023c00120221a7c04a81c5025e1f1c7ad87590cce1e3c197908e807f00b40548047007e387409c8f12808f000401380e5007a4854023815701f646940a484b901aa05cc3698496808f009c01585c1008d014e40c8160807f041c013802b0b8202a400080e5009a00b40088667271612bc0e6803f040a02ca01fc0a9000203940cc8ba5174e37047158049016e16e494386510bca021c10091e9007e029a016c0a9000200b4072803902f6076c029813d1b75014e90a81371b9900e600080e50072485402d4047a40a0f6201cc71b012204ec782402d805a011c029805900c6065c02b80390129018e09e8f0480b3000409e8ef6807307f401c869f23a23c3c0988f5280af00b402380530022015c0e2802d008e04f40088f170b723e5c06e8e4480af1ab41e84053808e00b409e8058808f00b400880a9000200dc01981c1013e019404281c3008e199c0758013010e014c108816b212d014e01b81c100ca03ac0098087010a070c00890490b5e1942023c02d03e202a4016803304220272019c043026e06fc7a381971ea500b6054817b036600b401b8033008604dc8af8f44808700dc00080651b2202142f081b901f603f48d281af02924334024810f03a60be4060802e806700b401b818502f6011c00880550002070404f8065049a02140e1804f01ba39b404480b122be249c3a48f4b0eda04240cf402d802206cc0bd8001026e04f476a8ef51e06037433381cd1c863c2c2dc8f96802302a401680110066010c0bd8053027a3bc2029c03722be04dc79b4043806604f4779803722be04dc79d403380663f840488dee806705ec0ed8dea80230004019817b03b60044013802b01ca2e545cb8be7028e035409e92151b750046019818502f6000403181ef008e014c04585c303ee03fc0f985e5249a00448b18043006a157c0bf844f02aa02dc77a8ee31c86089402b408b827a3c22029c03703e604dc8af8f4a806700cc0238053027a016409b8037011608448af8f5c811700dc8af8f4680b33c141088f1480af2a541848a1080a707bc03180010b8607dc07f81f30bca49340089163008600d42c9817f089e06ac02780c7152a284455689d906162a8a019c00101ca045402d402d8152000402b802d1fd600cc0728e1d0272029402d40338b9e01c400081ef006607dc0f985e5249a004401a817f034e085a019c1ef17ce352c6a680331eb612bc02480dd012a0004808908703ba411c2c780ab03ae0e1c21e8079038d00ce04a80012022421c0ee90470b1e00cc0b1805301ba079c055916901121d643b08665252e47b2016c0570152022c0f48205005a01647f981cf03de3ee40ec80e101ba39fa02cc0570152022c102802d0b821a7c000805900023f547bb81d901c2037472e40e18b1e0894070402d8002009c0728df1005a2e9c5d28be7028e035425792150092370405b90cd250e043c00c81430be2007c3fe40d5820e00f407d80ed01fa469400b80490972029c0be86a9188d022e02b80a900023f8c04580e51c1202ce09981391e924854783408b8b9e0004801808b0c8e414a045c1ef000201660fb81f30bca493401a87a7089e02ca02bc001038200ac0e4805901163f8c77385c303ee07cc7ca85e5249a040401a87a7089e015c21e823303ea2a4c14480d4811701640158001039207040c88fe91dce170c0fb81f30bca493408080350f4e113c21e8159011501660158001039207048238feb1dce170c0fb81f3032617949268101006a01643d3844f087a022e0458289152507d673b8e6b032239ca0f9c06308d107c609b8f46839f00040e781e92005071e852905b03d24242014d055005242220cec1f1033a071a0f8c19d2169071e85d863d206506760ce86350c8640da0ced0b70c7240aa0c0c15313d903d67a881911ec1039e6e88dcd03d2375205bc0e705e901e603c80b70b22047c912861d004a186203cc1c7019a07cc03c859903e1026e06e809a81c310dc1c3409b8156421c8088ec10f2e3faa03cc0cd038e07d42cd80270aba01941ec859d033a187c04d80e10002033401380dd05fa040403284b3095a1a640c080fd012e03d403c41f5838e03340f881f39ef2009a0f8c06501ae046c1ec81d3004a18742b787a483a718647d78782838f047c09480cd000e17042c886b3249a067430f861902de17b41ca81c701ae31c20e3c39518e20f540678503095e) (q (ReplayFast.packedGroup 6 0x160c2338623002618941e78d41004206dc4d0811d01f20ae2005c4c500020a1c10f804f001600444928605204206e430f40118a460052005c287098a00046728ce70016028400e8001050e002c06e82d88017013c14384930002007c41c915f05b2013c249883922be0474262800119ca339c10f800d0022020c030811f078203cc0d385030882109c02b800a803f131414380011e7e007c0978ef8803f1314143800119ca339c00f8048802b042c00a4011800e00440138007005242440158029000e4244008807f22be0f42014c007002201fc06b802d22be0004017813d005100be0178f00804f103c013402f8c8e3c7a016c1ad001a006c2078001026e00a2015c137003500a684890a50c8e409200dcf61003600047a18007002200a420786471ed100a600d8007004f035c0d6401b800e036a00bc0070022020c2f18001002d006600381b880270d44490400d800e0042004c1270035001600080090026070c444800d000a37a2006c06523e5002608e910d01ba002401580cd004d00260a380090019004e08e81c302ee05e40098003221a00a41d280d101bd004e01580cd02ee035c08e801302f205dc0e1807b0b2a16f42f2813503060ec403e87a9273d004e0a4814b015a17dc001811d24a201040098425003100ae003815c805305dc08e910d01a2017a010c149029900160e1802b000a22240e18005005a00ac00180c301d201240018591023a44340158b770b9e01c408181b70bca028c23e8222800b070c002802d00420474015807123e6443401a8237020900160158005005100866f1802103be07846ff402d80562ddc0a3825c805705dc17181788053000c0dd80b8803f03bc8d29191007a02e200ed1a50091006605f81a8802f009c0ea807a80171314244400982ca001e0048007028a053c0058003002e006405780a30f5100660058009000e003200bc425028e0e540bc400d800602e40d080d300a5002e0a2814f000e002c016803b0072017c5f3812f0266010c027920517ae0062005c0dd000e02e4004c017001a005c0058145029e00245f38007003a013c00c401d828a053c00480170002019492e801d02250036005800d0012001c0a2814f05e6172c05e9205026604bc0214019800200b46f4803e802f05140a78009002e002e00c814500121e54005814f17ce0004101814500121e54005814f03da07e49d3801d823601ca00cc14500121e54005814f005900360a2814f0012003400bd1071b221ae490280b4801b00340a280cd1ec207a47b4400d828a053c0048007001a3d2c01c806524ba3d3c31d8f46801b1ae47a84009800e0514004800d0d7200a400686b90d621adc003814500320004036801d01fa04649029293006e024c0fe85dd002e052407682af26fe026430f80a7042e419c7388229201100760978f0c8033053c00c8145136e054c4d74019828a042c0868019009e060449340198216006400686b10012001c178804f0d7205144938153061201b40fb89ce8033013c08080190216248200cc101029e266a006c007028a00340038145006500260038145019a01b40a7804f028a035c0f28061029203cc0788121022e001c0a28019001200ca00cc121022e001c0a28009001b03340174009803a17c42324007828a001c00480311e564d8c7c1800d003d00260668007028a00240f580188013051400380090002467c02083170d62045c066817902b6489406285bd074a18cc6748076801305dc003c045029e051419d804700124754003802a808f053c0a2833b023a0f6492e85690aba058423f85f8808b053c0a2833b008a49740678160808b0514022800921ae467c06686bc808b053c0a2833b17ce11ac94181010d62199c1b28207001247549028323008a00ac54c8096808b0cc41958724808706546dd81e91b8500fe01c82f101c6048c16e89ca805303d47ac401f8052007c78881bd1e29007e014801f030e3c3a005c03b2466002c0668018801712a49c581ed067615740b092790016310a01dc0010076017c2548667271615d40f68be702561574251826f007e013c07b832b00920334000811b033900fe01d805f0952013c092403b809e053c19e4033819a00cc0c881e920fd00be0c7802f213100e6073804b0426061c7a340198076006401c81bd1c6500ee84c90770396389201cc1b5003100ce0c79045036a4182017c1a520ed00b6000805c8057056c024804124f215842ae84fc805301bc6df401f839606d46df4019a0fe061c70d40118032004401d803101ba062200cc01100020064072800700824ab493c919f02ee05842b08075009213ec221814707aa011200cc0d300020064035808108be00440a3845902ea007c08e815b0312002c0038503261e023c083401f802200047958f7900e50066069801100f616541d9801100f616540bc815b0b7a17ac00f8019028204b40b3815f1ed5007e00088b30f51004600f8011000200a406e80d700a23b0405c86451d9a01e47654029803e00440148eb51d8208146da4029805a00ac000804d003e01ac06780d3017200bc03480790c8a00a2017c02b0712353402d84af00d204a422e401f805a00bc027803f006600e403580cf0712016c09e813f095e36fc5d0845d01fa007c8324033805a00bc00880d7006604f4746403f805e004401580d71d7a) (ReplayFast.packedGroup 3 0x2484492850d000a085c003800b0176019c011892f02a224b2002c04f004a24b408089210a8600044928c95102e1cbc18482ff0822245c48f83ad1235000e1b5818c800300040808017000a24e2000c019000600042fb8101009e0c2400a8017128a032c4a389170a1e156c1af8bd32766202c0078932802b062c00640038612005c49f4001800e000400a8003136d005608080011332013c4938011011a085a000c00100070474006925101a6160a000c001000602ec046800b042d000e000800d00060ebc1d8808d042e06c400a81690df9005600889c28003003400183af023a040402780011242051c212925101a6))) (q (ReplayFast.packedGroup 2 0xc4da830b002e251a001c0030015003e005802300ce000c4e4400b800a002c0078011042e009400b8726801f002c00381b91381002e0028001001626bc18580171281002e002800127261d3c18490d3002e224449e40098202013c0338171025a0024092801a80070014001800c800b013c49380010202) (q (ReplayFast.packedGroup 1 0x3400489a106d606344cd801314ca04446a085010e9e2614312896321a6001c0dc8375018a267c1248791042d00260048003800a00040058067001e) (ReplayFast.packedGroup 0 0x10202000c4cb8005009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36765 : (runProg 6 (evenMask 217) (s36765,get4 s36765 0) p36765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h78 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3855,(R Z7644 u104 104),(R u1 Z3 1)⟩,⟨(R Z1036 u92 92),Z5302,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1837,Z6116,Z1837,Z1837⟩,⟨(R u56 Z2748 56),Z6824,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z183,Z4258,Z7789,Z183⟩,⟨(R u56 Z1210 56),(R Z5436 u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2144,Z6280,Z2144,Z2144⟩,⟨Z2999,Z7017,Z2999,Z2999⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4565,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5620,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2326 109),Z6533,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R Z7237 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z921,(R (R Z5125 u14 14) u78 78),Z921,Z921⟩,⟨Z1604,Z5964,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3594,Z7503,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7668,(R u1 Z36 1)⟩,⟨Z1101,Z5331,Z1101,Z1101⟩,⟨(R Z1869 u104 104),Z6152,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2785,(R Z6858 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z286 72),Z4316,(R (R Z7816 u64 64) u104 104),(R u72 Z286 72)⟩,⟨Z1254,Z5472,Z1254,Z1254⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨Z3043,Z7091,Z3043,Z3043⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5062 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5673 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6564,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z7285,Z3325,Z3325⟩⟩,⟨⟨Z958,(R (R Z5147 u14 14) u78 78),Z958,Z958⟩,⟨Z1712,(R Z6000 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6700 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,Z7532,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4143 u14 14) u78 78),Z7738,(R u65 Z68 65)⟩,⟨Z1143,Z5358,Z1143,Z1143⟩,⟨Z1956,Z6200,Z1956,Z1956⟩,⟨(R u56 Z2852 56),Z6903,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z334 72),Z4384,(R Z7848 u64 64),(R u72 Z334 72)⟩,⟨Z1350,Z5530,Z1350,Z1350⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7145 u104 104),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5082 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5719,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6594,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,Z7341,Z3382,Z3382⟩⟩,⟨⟨Z988,(R (R Z5181 u14 14) u78 78),Z988,Z988⟩,⟨(R Z1786 u39 39),Z6030,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),Z6757,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,Z7552,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4172 u14 14) u78 78),(R Z7758 u64 64),(R u65 Z116 65)⟩,⟨Z1183,Z5389,Z1183,Z1183⟩,⟨(R (R u103 Z2024 103) u104 104),Z6242,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4494,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1380,Z5589,Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R Z6462 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,Z7203,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5103 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),Z5816,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R Z7376 u64 64) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u28 Z1004 28),Z5237,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1821,(R Z6072 u104 104),Z1821,Z1821⟩,⟨(R u124 Z2669 124),Z6799,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3793,(R Z7589 u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7651 u64 64),(R u65 Z19 65)⟩,⟨(R Z1040 u92 92),Z5314,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1848,Z6124,Z1848,Z1848⟩,⟨Z2754,Z6841,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z4273,(R Z7798 u104 104),(R u1 Z195 1)⟩,⟨(R u56 Z1219 56),Z5442,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2156,Z6350,Z2156,Z2156⟩,⟨(R u124 Z3026 124),Z7039,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4596 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5641,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2331 45),(R Z6540 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3293,Z7251,Z3293,Z3293⟩⟩,⟨⟨Z925,(R (R Z5129 u14 14) u78 78),Z925,Z925⟩,⟨(R u80 Z1642 80),Z5976,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,Z7507,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4124 u14 14) u78 78),Z7674,(R u1 Z40 1)⟩,⟨Z1111,Z5340,Z1111,Z1111⟩,⟨(R u109 Z1906 109),(R Z6168 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2827 103),Z6864,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,Z4326,Z7825,Z300⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z6392,Z2224,Z2224⟩,⟨(R u124 Z3080 124),Z7108,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5067 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5687 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6572 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3331,Z7311,Z3331,Z3331⟩⟩,⟨⟨Z967,(R (R Z5155 u14 14) u78 78),Z967,Z967⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6714,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,(R Z7538 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4150 u14 14) u78 78),(R Z7742 u104 104),Z88⟩,⟨Z1147,Z5364,Z1147,Z1147⟩,⟨Z1969,Z6208,Z1969,Z1969⟩,⟨(R (R u56 Z2861 56) u64 64),Z6919,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4418,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),Z5540,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2251 12),Z6432,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7152,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5088 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5741,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2471 80),(R Z6600 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3388,Z7355,Z3388,Z3388⟩⟩,⟨⟨Z992,(R (R Z5192 u14 14) u78 78),Z992,Z992⟩,⟨(R Z1791 u39 39),Z6040,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,(R Z7556 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4187 u14 14) u78 78),(R Z7765 u64 64),(R u65 Z126 65)⟩,⟨Z1193,Z5406,Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),Z6254,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2968 u60 60),(R Z6993 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4518,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5598,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6470,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,Z7208,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5852 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6634,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7387 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1008,Z5247,Z1008,Z1008⟩,⟨Z1825,Z6080,Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6806,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3823,Z7598,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7660 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z5320 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6136,Z1858,Z1858⟩,⟨Z2777,Z6846,Z2777,Z2777⟩⟩,⟨⟨Z244,Z4280,(R (R Z7802 u64 64) u104 104),Z244⟩,⟨Z1232,Z5454,Z1232,Z1232⟩,⟨Z2162,Z6362,Z2162,Z2162⟩,⟨(R u124 Z3031 124),Z7061,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z531,(R Z4667 u106 106),Z531,Z531⟩,⟨(R u29 Z1472 29),Z5653,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6546,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3302 124),Z7259,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z931,(R (R Z5136 u14 14) u78 78),Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5984,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6681,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4130 u14 14) u78 78),Z7680,(R u1 Z44 1)⟩,⟨Z1122,(R Z5345 u106 106),Z1122,Z1122⟩,⟨Z1928,Z6180,Z1928,Z1928⟩,⟨(R u103 Z2833 103),Z6872,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4336,Z7833,(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,Z5501,Z1307,Z1307⟩,⟨Z2233,Z6404,Z2233,Z2233⟩,⟨(R u124 Z3086 124),Z7128,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5073 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),Z5697,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3341,Z7316,Z3341,Z3341⟩⟩,⟨⟨Z971,(R (R Z5160 u14 14) u78 78),Z971,Z971⟩,⟨Z1751,Z6014,Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z6730 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3690,(R Z7542 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4155 u14 14) u78 78),(R (R Z7747 u64 64) u104 104),(R u1 Z92 1)⟩,⟨Z1158,Z5376,Z1158,Z1158⟩,⟨(R Z1974 u104 104),Z6216,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2893,Z6950,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z380 72),Z4448,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1358,(R Z5552 u106 106),Z1358,Z1358⟩,⟨(R u12 Z2260 12),Z6440,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7166 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5092 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5772 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),(R Z6608 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3463,(R Z7361 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z996,Z5202,Z996,Z996⟩,⟨Z1799,Z6052,Z1799,Z1799⟩,⟨Z2626,(R Z6771 u104 104),Z2626,Z2626⟩,⟨Z3761,Z7569,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,(R Z7771 u104 104),(R u65 Z130 65)⟩,⟨Z1198,Z5418,Z1198,Z1198⟩,⟨(R u56 Z2044 56),(R Z6262 u104 104),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2973 124),(R Z7000 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4531,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),Z5606,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2318 109),Z6478,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3235 u64 64),Z7217,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,(R (R Z5114 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1582 93),(R Z5922 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6644,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,Z7491,Z3527,Z3527⟩⟩,⟨⟨Z1019,Z5256,Z1019,Z1019⟩,⟨Z1829,Z6088,Z1829,Z1829⟩,⟨(R u113 Z2719 113),Z6811,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3830,(R (R Z7611 u64 64) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7664 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z5326,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z6144,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2781 u120 120),Z6850,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4294,(R (R Z7807 u64 64) u104 104),(R Z270 u8 8)⟩,⟨(R u72 Z1239 72),Z5462,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2199,Z6374,Z2199,Z2199⟩,⟨(R u124 Z3035 124),Z7086,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z555,(R (R Z5058 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1483 29),Z5661,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6554,Z2382,Z2382⟩,⟨Z3317,(R (R Z7271 u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z936,(R (R (R Z5141 u14 14) u78 78) u106 106),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5993,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6688 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,Z7526,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4136 u14 14) u78 78),(R Z7733 u104 104),(R u65 Z64 65)⟩,⟨Z1134,Z5352,Z1134,Z1134⟩,⟨Z1940,Z6188,Z1940,Z1940⟩,⟨(R u56 Z2844 56),(R Z6877 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4374,Z7844,(R u72 Z329 72)⟩,⟨(R u28 Z1322 28),Z5522,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2238,Z6416,Z2238,Z2238⟩,⟨(R u124 Z3095 124),Z7132,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5077 u14 14) u78 78),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1499 93),Z5708,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6586,Z2435,Z2435⟩,⟨Z3359,Z7323,Z3359,Z3359⟩⟩,⟨⟨Z983,(R (R (R Z5173 u14 14) u78 78) u106 106),Z983,Z983⟩,⟨(R Z1762 u106 106),Z6022,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),Z6752,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3718,Z7546,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4166 u14 14) u78 78),Z7752,(R u1 Z102 1)⟩,⟨Z1170,(R Z5383 u106 106),Z1170,Z1170⟩,⟨(R u103 Z2016 103),Z6228,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2927 113),Z6957,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z385 72),Z4470,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u28 Z1368 28),Z5575,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u124 Z2285 124),Z6454,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3179 u64 64),Z7181,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z776,(R (R Z5097 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1554 29),(R Z5800 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),(R Z6616 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,(R Z7369 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u28 Z1000 28),(R Z5215 u106 106),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R Z2652 u60 60),(R Z6778 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3765,Z7573,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4234,Z7776,(R u72 Z173 72)⟩,⟨Z1202,Z5431,Z1202,Z1202⟩,⟨(R u109 Z2121 109),Z6272,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2985 124),(R Z7010 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4550,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u28 Z1415 28),Z5615,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2322 109),Z6486,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3247,Z7231,Z3247,Z3247⟩⟩,⟨⟨Z906,(R (R Z5118 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1592 93),Z5956,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6654,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3540,Z7495,Z3540,Z3540⟩⟩,⟨⟨Z1027,Z5271,Z1027,Z1027⟩,⟨Z1833,Z6104,Z1833,Z1833⟩,⟨(R u56 Z2736 56),Z6819,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3849,Z7625,Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3857,Z7645,(R u1 Z8 1)⟩,⟨(R Z1037 u92 92),Z5305,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1838,Z6118,Z1838,Z1838⟩,⟨(R u56 Z2749 56),Z6826,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z186 72),Z4262,(R Z7790 u64 64),(R u72 Z186 72)⟩,⟨Z1212,Z5437,Z1212,Z1212⟩,⟨Z2150,Z6284,Z2150,Z2150⟩,⟨Z3012,(R Z7021 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4568,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u28 Z1424 28),Z5623,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2328 109),Z6534,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,Z7248,Z3261,Z3261⟩⟩,⟨⟨Z922,(R (R Z5126 u14 14) u78 78),Z922,Z922⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,(R Z7504 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7670,(R u1 Z37 1)⟩,⟨Z1102,Z5334,Z1102,Z1102⟩,⟨(R Z1870 u104 104),Z6154,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2786 u120 120),(R Z6861 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4318,Z7818,(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),(R Z5474 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2219,Z6384,Z2219,Z2219⟩,⟨Z3044,Z7093,Z3044,Z3044⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5063 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5674,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R Z6566 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z7307,Z3326,Z3326⟩⟩,⟨⟨Z959,(R (R Z5148 u14 14) u78 78),Z959,Z959⟩,⟨Z1723,Z6001,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6704,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3645,Z7533,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4146 u14 14) u78 78),Z7739,(R u65 Z69 65)⟩,⟨Z1144,Z5361,Z1144,Z1144⟩,⟨Z1957,(R Z6202 u104 104),Z1957,Z1957⟩,⟨(R u56 Z2853 56),Z6907,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4386,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1351,Z5533,Z1351,Z1351⟩,⟨Z2243,Z6426,Z2243,Z2243⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7146 u104 104),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z618,(R (R Z5083 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1505 29),Z5720,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6596,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3384,(R Z7342 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z989,(R (R Z5182 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1787 u39 39),Z6034,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,Z7553,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4182 u14 14) u78 78),Z7760,(R u65 Z117 65)⟩,⟨Z1184,(R Z5398 u106 106),Z1184,Z1184⟩,⟨(R (R u103 Z2025 103) u104 104),Z6244,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2952,(R Z6974 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4496,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1400,Z5592,Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z6464 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3199,Z7205,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5104 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5841 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7377,Z3496,Z3496⟩⟩,⟨⟨Z1005,Z5241,Z1005,Z1005⟩,⟨Z1822,Z6074,Z1822,Z1822⟩,⟨(R u124 Z2674 124),Z6800,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3794,Z7590,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7652 u104 104),(R u65 Z21 65)⟩,⟨(R Z1041 u92 92),Z5315,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1852,Z6130,Z1852,Z1852⟩,⟨Z2768,Z6842,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4274,(R Z7799 u104 104),(R u65 Z221 65)⟩,⟨Z1228,Z5443,Z1228,Z1228⟩,⟨Z2158,Z6352,Z2158,Z2158⟩,⟨(R u124 Z3028 124),Z7043,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4614,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5645,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u45 Z2332 45),Z6541,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3294,Z7255,Z3294,Z3294⟩⟩,⟨⟨Z926,(R (R (R Z5131 u14 14) u78 78) u106 106),Z926,Z926⟩,⟨(R u80 Z1648 80),Z5978,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,Z7508,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4126 u14 14) u78 78),(R Z7677 u64 64),(R u1 Z41 1)⟩,⟨Z1114,Z5341,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6170,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),Z6867,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z314,Z4330,(R Z7826 u64 64),Z314⟩,⟨(R u93 Z1292 93),(R Z5489 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,Z6396,Z2225,Z2225⟩,⟨(R u124 Z3081 124),(R Z7110 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z564,(R (R Z5068 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1492 93),(R Z5692 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6573,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,(R Z7312 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z968,(R (R Z5156 u14 14) u78 78),Z968,Z968⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R Z6723 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3671,(R Z7539 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4151 u14 14) u78 78),(R Z7743 u104 104),(R u1 Z89 1)⟩,⟨Z1148,Z5368,Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z6210,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6946,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z343,Z4422,Z343,Z343⟩,⟨(R Z1355 u92 92),Z5541,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2253,Z6434,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7153,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5089 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5742,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),(R Z6602 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3434,Z7356,Z3434,Z3434⟩⟩,⟨⟨Z993,Z5196,Z993,Z993⟩,⟨(R u103 Z1796 103),Z6046,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z6767,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7559,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4188 u14 14) u78 78),(R Z7767 u64 64),(R u65 Z127 65)⟩,⟨Z1195,Z5410,Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z6256,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2969 u60 60),Z6994,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4526 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),Z5599,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z6472,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z7209,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5109 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z5855,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6636,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩,⟨⟨(R u28 Z1009 28),Z5248,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1826,Z6082,Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6808,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3826,(R Z7605 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R Z7661 u104 104),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5321,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,(R Z6138 u104 104),Z1859,Z1859⟩,⟨Z2778,(R Z6847 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z247,(R Z4288 u106 106),(R Z7803 u104 104),Z247⟩,⟨(R u72 Z1233 72),Z5455,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R u124 Z3032 124),Z7082,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z550,Z4687,Z550,Z550⟩,⟨(R u29 Z1473 29),Z5654,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6548,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3303 124),(R Z7265 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z932,(R (R Z5137 u14 14) u78 78),Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5989,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6682,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R Z7523 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4131 u14 14) u78 78),(R Z7681 u64 64),(R u1 Z45 1)⟩,⟨Z1125,Z5347,Z1125,Z1125⟩,⟨Z1930,Z6182,Z1930,Z1930⟩,⟨(R Z2835 u120 120),(R Z6873 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4342 u106 106),Z7835,(R (R Z324 u8 8) u39 39)⟩,⟨(R u28 Z1309 28),Z5508,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨(R u124 Z3089 124),(R Z7129 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5074 u14 14) u78 78),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1496 93),Z5700,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6580,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3351,(R Z7319 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z979,(R (R Z5163 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1759 u106 106),Z6016,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2587 49),Z6738,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R Z7543 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4162 u14 14) u78 78) u106 106),Z7748,(R u1 Z99 1)⟩,⟨Z1160,Z5377,Z1160,Z1160⟩,⟨Z1975,Z6218,Z1975,Z1975⟩,⟨(R u49 Z2895 49),(R Z6951 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4452,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1359 u92 92),Z5553,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2273,Z6444,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7169 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5093 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R Z5773 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z6610 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R Z7362 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u28 Z997 28),Z5203,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u103 Z1808 103),Z6054,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z6772,Z2628,Z2628⟩,⟨Z3762,(R Z7570 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4210,(R Z7773 u104 104),Z141⟩,⟨Z1199,Z5421,Z1199,Z1199⟩,⟨(R u56 Z2047 56),(R Z6264 u104 104),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2976 124),Z7002,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1411 u92 92),Z5608,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),Z6480,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R Z7219 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z895,(R (R Z5115 u14 14) u78 78),Z895,Z895⟩,⟨(R u93 Z1583 93),Z5926,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6648,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,Z7492,Z3528,Z3528⟩⟩,⟨⟨Z1021,Z5259,Z1021,Z1021⟩,⟨Z1830,Z6090,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6812,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3843,Z7612,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7665 u104 104),(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),Z5327,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),Z6146,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2782 u120 120),(R Z6855 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4306,(R Z7808 u104 104),(R u72 Z276 72)⟩,⟨(R u72 Z1241 72),Z5464,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2209,Z6376,Z2209,Z2209⟩,⟨Z3037,(R Z7087 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z556,(R (R Z5059 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1484 93),Z5663,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6556,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7273,Z3318,Z3318⟩⟩,⟨⟨Z941,(R (R Z5142 u14 14) u78 78),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6690,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,Z7529,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4138 u14 14) u78 78),Z7734,(R u65 Z65 65)⟩,⟨Z1136,Z5353,Z1136,Z1136⟩,⟨Z1941,Z6194,Z1941,Z1941⟩,⟨(R u56 Z2846 56),(R Z6882 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4376,(R Z7845 u64 64),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u28 Z1323 28),Z5523,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2239,(R Z6418 u104 104),Z2239,Z2239⟩,⟨(R u124 Z3099 124),(R Z7136 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5078 u14 14) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1500,(R Z5710 u106 106),Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6588,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3373,(R Z7324 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z984,(R (R (R Z5176 u14 14) u78 78) u106 106),Z984,Z984⟩,⟨(R Z1763 u106 106),Z6024,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),Z6754,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3719,Z7547,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4167 u14 14) u78 78),(R Z7753 u64 64),(R u1 Z103 1)⟩,⟨Z1172,Z5384,Z1172,Z1172⟩,⟨(R u103 Z2020 103),(R Z6232 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2933 113),(R Z6958 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4474,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u28 Z1369 28),Z5586,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6456,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3180 u64 64),Z7183,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5100 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5801 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6618 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7370 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z1001,Z5217,Z1001,Z1001⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨(R u124 Z2662 124),Z6793,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3767,Z7576,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4253,Z7777,(R u72 Z174 72)⟩,⟨Z1203,Z5432,Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6274,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),(R Z7011 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4551,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5616,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2323 109),Z6488,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,Z7233,Z3255,Z3255⟩⟩,⟨⟨Z907,(R (R (R Z5120 u14 14) u78 78) u106 106),Z907,Z907⟩,⟨(R u93 Z1593 93),Z5958,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6656,Z2522,Z2522⟩,⟨Z3585,Z7497,Z3585,Z3585⟩⟩,⟨⟨Z1028,(R Z5278 u106 106),Z1028,Z1028⟩,⟨Z1834,Z6106,Z1834,Z1834⟩,⟨Z2742,(R Z6821 u104 104),Z2742,Z2742⟩,⟨Z3850,(R Z7626 u64 64),Z3850,Z3850⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,Z7646,(R u1 Z11 1)⟩,⟨Z1038,Z5306,Z1038,Z1038⟩,⟨Z1846,Z6120,Z1846,Z1846⟩,⟨(R u56 Z2750 56),Z6839,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z191 u76 76),Z4266,(R Z7795 u64 64),(R Z191 u76 76)⟩,⟨(R u56 Z1214 56),Z5438,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2151,Z6288,Z2151,Z2151⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5636 u106 106),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2329,Z6536,Z2329,Z2329⟩,⟨Z3263,(R Z7249 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z923,(R (R Z5127 u14 14) u78 78),Z923,Z923⟩,⟨(R (R Z1630 u16 16) u64 64),Z5968,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6670 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,Z7505,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4122 u14 14) u78 78),(R Z7672 u64 64),(R u1 Z38 1)⟩,⟨Z1107,Z5335,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6156,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R (R Z6862 u64 64) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z292,Z4319,(R Z7822 u64 64),Z292⟩,⟨(R u93 Z1281 93),Z5475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z6386,Z2220,Z2220⟩,⟨Z3051,(R Z7094 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5064 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5678,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z6568 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,Z7308,Z3327,Z3327⟩⟩,⟨⟨Z960,(R (R (R Z5150 u14 14) u78 78) u106 106),Z960,Z960⟩,⟨Z1733,Z6002,Z1733,Z1733⟩,⟨Z2574,(R Z6708 u64 64),Z2574,Z2574⟩,⟨Z3647,Z7534,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4147 u14 14) u78 78),(R Z7740 u64 64),(R u65 Z70 65)⟩,⟨Z1145,Z5362,Z1145,Z1145⟩,⟨Z1967,(R Z6204 u104 104),Z1967,Z1967⟩,⟨(R u56 Z2856 56),(R Z6909 u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4388,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1352,Z5536,Z1352,Z1352⟩,⟨(R u12 Z2246 12),Z6428,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7147 u104 104),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5086 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5723,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6598 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3385,Z7353,Z3385,Z3385⟩⟩,⟨⟨Z990,(R (R Z5185 u14 14) u78 78),Z990,Z990⟩,⟨(R Z1788 u39 39),Z6036,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6759,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3737,Z7554,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4183 u14 14) u78 78),Z7761,(R u65 Z118 65)⟩,⟨Z1187,(R Z5401 u106 106),Z1187,Z1187⟩,⟨(R (R u103 Z2026 103) u104 104),Z6246,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2965,Z6975,Z2965,Z2965⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4510,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1402,Z5596,Z1402,Z1402⟩,⟨(R u45 Z2312 45),Z6466,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,Z7206,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5105 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5842 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6630,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7378,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z1006 28),Z5242,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1823,Z6076,Z1823,Z1823⟩,⟨(R Z2677 u120 120),Z6801,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3799,Z7592,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7653,(R u65 Z22 65)⟩,⟨Z1042,Z5317,Z1042,Z1042⟩,⟨Z1853,Z6132,Z1853,Z1853⟩,⟨Z2769,Z6843,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4276,(R Z7800 u104 104),(R u65 Z226 65)⟩,⟨Z1229,Z5444,Z1229,Z1229⟩,⟨Z2159,Z6354,Z2159,Z2159⟩,⟨(R u124 Z3029 124),(R Z7045 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4651 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5646,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6542,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),(R Z7256 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z927,(R (R Z5132 u14 14) u78 78),Z927,Z927⟩,⟨(R u80 Z1652 80),Z5980,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2531 49),Z6678,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,Z7509,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4127 u14 14) u78 78),Z7678,(R u1 Z42 1)⟩,⟨Z1117,Z5342,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6172,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),(R Z6868 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4332,(R Z7829 u64 64),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),(R Z5492 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R Z6400 u64 64),Z2229,Z2229⟩,⟨(R u124 Z3083 124),Z7111,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5071 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6574,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3335,Z7313,Z3335,Z3335⟩⟩,⟨⟨Z969,(R (R (R Z5158 u14 14) u78 78) u106 106),Z969,Z969⟩,⟨Z1737,Z6010,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6724,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3677,(R Z7540 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4152 u14 14) u78 78),(R Z7745 u104 104),(R u1 Z90 1)⟩,⟨Z1154,Z5373,Z1154,Z1154⟩,⟨(R Z1972 u104 104),Z6212,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6947,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4426,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1356 u92 92),Z5542,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u12 Z2255 12),Z6436,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7157 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R (R Z5090 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1530 93),(R Z5754 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),(R Z6604 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3460,Z7357,Z3460,Z3460⟩⟩,⟨⟨(R u28 Z994 28),Z5198,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u103 Z1797 103),Z6048,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),Z6769,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,(R Z7560 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4190,(R Z7769 u104 104),(R u65 Z128 65)⟩,⟨Z1196,Z5411,Z1196,Z1196⟩,⟨Z2041,Z6258,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z6995,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4527 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),(R Z5601 u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z6474,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z7213,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5110 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5868,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7391 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1016,Z5249,Z1016,Z1016⟩,⟨Z1827,Z6084,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z6809,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3827,(R Z7607 u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7662 u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5322,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z6140 u104 104),Z1860,Z1860⟩,⟨Z2779,(R Z6848 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4290,(R Z7804 u104 104),(R (R Z268 u8 8) u14 14)⟩,⟨(R u72 Z1235 72),(R Z5457 u106 106),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨(R u124 Z3033 124),Z7083,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z551,Z4731,Z551,Z551⟩,⟨(R u29 Z1476 29),Z5657,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z6550,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3309 124),(R Z7266 u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z933,(R (R Z5138 u14 14) u78 78),Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5990,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6683,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,Z7524,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4134 u14 14) u78 78),Z7682,(R u65 Z62 65)⟩,⟨Z1132,Z5350,Z1132,Z1132⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨(R u56 Z2841 56),Z6875,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4366,(R Z7836 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 Z1311 28),Z5515,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2236,Z6412,Z2236,Z2236⟩,⟨(R u124 Z3090 124),Z7130,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5075 u14 14) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),Z5701,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6582,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3352,Z7320,Z3352,Z3352⟩⟩,⟨⟨Z980,(R (R Z5164 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1760 u106 106),Z6018,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2588 49),Z6741,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R Z7544 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4163 u14 14) u78 78) u106 106),Z7749,(R u1 Z100 1)⟩,⟨Z1165,Z5380,Z1165,Z1165⟩,⟨(R Z1976 u104 104),Z6220,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2902 49),Z6952,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z382 72),Z4462,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1360,(R Z5566 u106 106),Z1360,Z1360⟩,⟨(R u124 Z2274 124),(R Z6446 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3158,Z7178,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1552 u78 78),Z5777,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2492 49),(R Z6612 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,Z7363,Z3465,Z3465⟩⟩,⟨⟨(R u28 Z998 28),Z5206,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u103 Z1809 103),Z6056,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u56 Z2641 56),Z6773,(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3763,Z7571,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4230,(R Z7774 u104 104),(R u12 Z161 12)⟩,⟨Z1200,Z5426,Z1200,Z1200⟩,⟨(R (R Z2052 u8 8) u39 39),Z6268,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2979,Z7004,Z2979,Z2979⟩⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨Z1412,(R Z5610 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6482,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z7228,Z3242,Z3242⟩⟩,⟨⟨Z904,(R (R Z5116 u14 14) u78 78),Z904,Z904⟩,⟨(R u93 Z1590 93),Z5935,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6651 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,(R Z7493 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z1022,Z5262,Z1022,Z1022⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,⟨Z2731,Z6813,Z2731,Z2731⟩,⟨Z3847,(R Z7617 u64 64),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3882,(R (R Z7666 u64 64) u104 104),(R u65 Z34 65)⟩,⟨Z1091,Z5328,Z1091,Z1091⟩,⟨(R Z1867 u104 104),Z6148,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2783 u120 120),(R Z6856 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4310,(R Z7810 u104 104),(R u72 Z277 72)⟩,⟨(R u72 Z1244 72),(R Z5466 u106 106),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2211,Z6378,Z2211,Z2211⟩,⟨Z3038,Z7088,Z3038,Z3038⟩⟩,⟨⟨Z557,(R (R Z5060 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1485 93),Z5666,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6558,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,(R Z7277 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z944,(R (R Z5143 u14 14) u78 78),Z944,Z944⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5996,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6692,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7530 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4139 u14 14) u78 78),Z7735,(R u65 Z66 65)⟩,⟨Z1140,Z5354,Z1140,Z1140⟩,⟨Z1943,Z6196,Z1943,Z1943⟩,⟨(R u56 Z2847 56),Z6887,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4378,Z7846,(R u72 Z332 72)⟩,⟨Z1327,Z5526,Z1327,Z1327⟩,⟨Z2240,(R Z6420 u104 104),Z2240,Z2240⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7137 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5079 u14 14) u78 78),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1501 29),Z5711,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z6590,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(R Z7331 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z985,(R (R (R Z5177 u14 14) u78 78) u106 106),Z985,Z985⟩,⟨Z1765,(R Z6026 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6755,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3722,Z7550,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4170 u14 14) u78 78),Z7754,(R u1 Z104 1)⟩,⟨Z1180,Z5385,Z1180,Z1180⟩,⟨(R u103 Z2021 103),Z6238,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2939 113),Z6964,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4476,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1370 28),Z5587,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2297 45),Z6458,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),(R Z7187 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5101 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1556 29),Z5805,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z6620 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z7371 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z1002,Z5220,Z1002,Z1002⟩,⟨Z1819,Z6068,Z1819,Z1819⟩,⟨(R u124 Z2663 124),Z6794,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3771,(R Z7577 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4254,(R Z7781 u64 64),(R u72 Z179 72)⟩,⟨(R u56 Z1205 56),Z5433,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2128 109),Z6276,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,(R (R Z7015 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4556,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u28 Z1418 28),(R Z5618 u106 106),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2324 109),(R Z6490 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7234,Z3258,Z3258⟩⟩,⟨⟨Z908,(R (R Z5121 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1594 93),Z5960,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,(R Z7500 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z1031,Z5279,Z1031,Z1031⟩,⟨Z1835,Z6108,Z1835,Z1835⟩,⟨Z2743,Z6822,Z2743,Z2743⟩,⟨Z3852,(R Z7629 u64 64),Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7647,(R u1 Z18 1)⟩,⟨(R Z1039 u92 92),Z5313,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1847,Z6122,Z1847,Z1847⟩,⟨Z2751,(R Z6840 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z194,Z4270,(R Z7797 u104 104),Z194⟩,⟨(R u56 Z1216 56),Z5441,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2152,(R Z6292 u64 64),Z2152,Z2152⟩,⟨(R Z3023 u60 60),(R Z7030 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4593 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5638,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2330 45),(R Z6538 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3291 124),Z7250,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z924,(R (R Z5128 u14 14) u78 78),Z924,Z924⟩,⟨Z1641,Z5974,Z1641,Z1641⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4123 u14 14) u78 78),Z7673,(R u1 Z39 1)⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z6164,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2796 56),Z6863,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4322,Z7823,(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),Z5476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,Z6388,Z2223,Z2223⟩,⟨(R u124 Z3079 124),(R Z7106 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5066 u14 14) u78 78) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5679,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6570 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z7310,Z3328,Z3328⟩⟩,⟨⟨Z962,(R (R Z5152 u14 14) u78 78),Z962,Z962⟩,⟨Z1734,Z6004,Z1734,Z1734⟩,⟨Z2575,(R Z6712 u64 64),Z2575,Z2575⟩,⟨Z3649,Z7536,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4149 u14 14) u78 78),(R Z7741 u104 104),(R u65 Z71 65)⟩,⟨Z1146,Z5363,Z1146,Z1146⟩,⟨Z1968,Z6206,Z1968,Z1968⟩,⟨(R u56 Z2859 56),Z6918,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z340,(R Z4394 u106 106),Z340,Z340⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z6430,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3105,(R (R Z7151 u64 64) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5087 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5724,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),(R Z6599 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3386,(R Z7354 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z5186 u14 14) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z6763 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,Z7555,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4186 u14 14) u78 78),(R Z7762 u64 64),(R u65 Z125 65)⟩,⟨Z1191,Z5403,Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u104 104),Z6248,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2967 u60 60),(R Z6981 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z406,Z4514,Z406,Z406⟩,⟨Z1403,Z5597,Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z6468,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,(R Z7207 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5106 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5845 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6632,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7382 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u28 Z1007 28),Z5245,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1824,Z6078,Z1824,Z1824⟩,⟨Z2681,(R Z6805 u64 64),Z2681,Z2681⟩,⟨Z3800,(R Z7596 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7655,(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5318,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨Z2770,Z6844,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),Z4277,(R Z7801 u104 104),(R u65 Z232 65)⟩,⟨(R u72 Z1230 72),Z5449,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2160,Z6356,Z2160,Z2160⟩,⟨(R u124 Z3030 124),Z7054,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z524,(R Z4652 u106 106),Z524,Z524⟩,⟨(R u29 Z1470 29),Z5652,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z6544,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3297 124),(R Z7257 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z929,(R (R Z5133 u14 14) u78 78),Z929,Z929⟩,⟨(R Z1654 u92 92),Z5982,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R Z7511 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u14 14) u78 78),Z7679,(R u1 Z43 1)⟩,⟨Z1119,Z5343,Z1119,Z1119⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u103 Z2832 103),Z6869,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4334,(R Z7831 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),(R Z5493 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u124 Z3084 124),(R Z7117 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5072 u14 14) u78 78),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1494 93),Z5696,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6576,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z7314,Z3339,Z3339⟩⟩,⟨⟨Z970,(R (R Z5159 u14 14) u78 78),Z970,Z970⟩,⟨Z1750,Z6012,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z6725,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3689,(R Z7541 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4154 u14 14) u78 78),(R Z7746 u104 104),(R u1 Z91 1)⟩,⟨Z1155,(R Z5375 u106 106),Z1155,Z1155⟩,⟨(R Z1973 u104 104),Z6214,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6949,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4445,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1357 u92 92),(R Z5544 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u12 Z2257 12),Z6438,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7165,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5091 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5759,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),(R Z6606 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3462,Z7358,Z3462,Z3462⟩⟩,⟨⟨Z995,Z5199,Z995,Z995⟩,⟨(R u103 Z1798 103),Z6050,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),Z6770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,Z7568,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,(R Z7770 u104 104),(R u65 Z129 65)⟩,⟨Z1197,Z5417,Z1197,Z1197⟩,⟨(R u56 Z2042 56),Z6260,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2972 u60 60),Z6996,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4530,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1409 u92 92),Z5603,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),Z6476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u64 64),(R Z7214 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5113 u14 14) u78 78),Z883,Z883⟩,⟨(R u93 Z1581 93),Z5907,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6640,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,Z7489,Z3506,Z3506⟩⟩,⟨⟨Z1018,Z5253,Z1018,Z1018⟩,⟨Z1828,Z6086,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z6810 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3829,(R Z7608 u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7663 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5325,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z6142,Z1864,Z1864⟩,⟨Z2780,Z6849,Z2780,Z2780⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4292,(R Z7806 u104 104),(R (R Z269 u8 8) u14 14)⟩,⟨Z1238,Z5459,Z1238,Z1238⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨(R u124 Z3034 124),Z7085,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z554,(R (R Z5057 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1477 29),Z5658,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z6552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3314 u120 120),(R Z7270 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z934,(R (R Z5139 u14 14) u78 78),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6684,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,Z7525,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4135 u14 14) u78 78),(R Z7684 u64 64),(R u65 Z63 65)⟩,⟨Z1133,Z5351,Z1133,Z1133⟩,⟨Z1937,Z6186,Z1937,Z1937⟩,⟨(R u56 Z2843 56),Z6876,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4370,(R Z7839 u64 64),(R u72 Z328 72)⟩,⟨(R u28 Z1321 28),Z5519,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2237,Z6414,Z2237,Z2237⟩,⟨(R u124 Z3092 124),Z7131,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5076 u14 14) u78 78),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1498 93),Z5707,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z6584,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3357,Z7322,Z3357,Z3357⟩⟩,⟨⟨Z982,(R (R (R Z5172 u14 14) u78 78) u106 106),Z982,Z982⟩,⟨Z1761,Z6020,Z1761,Z1761⟩,⟨(R u49 Z2589 49),Z6748,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3716,(R (R Z7545 u64 64) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4164 u14 14) u78 78) u106 106),Z7751,(R u1 Z101 1)⟩,⟨Z1167,Z5381,Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z6224,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2921 113),Z6953,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4466,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 Z1363 28),(R Z5570 u106 106),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u124 Z2276 124),(R Z6448 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3176,(R Z7180 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5096 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,(R Z5796 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2497 49),(R Z6614 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,Z7364,Z3467,Z3467⟩⟩,⟨⟨Z999,Z5212,Z999,Z999⟩,⟨(R u103 Z1810 103),Z6062,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u56 Z2647 56),Z6774,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3764,Z7572,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4232,(R (R Z7775 u64 64) u104 104),(R Z164 u8 8)⟩,⟨Z1201,Z5429,Z1201,Z1201⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),(R Z7009 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4547,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u28 Z1414 28),Z5611,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2321 109),Z6484,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3246,(R Z7230 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z905,(R (R Z5117 u14 14) u78 78),Z905,Z905⟩,⟨(R u93 Z1591 93),Z5954,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z6652 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,Z7494,Z3536,Z3536⟩⟩,⟨⟨Z1025,Z5263,Z1025,Z1025⟩,⟨Z1832,(R Z6100 u64 64),Z1832,Z1832⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩,⟨Z3848,(R Z7622 u64 64),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z7667,Z35⟩,⟨Z1095,Z5330,Z1095,Z1095⟩,⟨Z1868,Z6150,Z1868,Z1868⟩,⟨(R Z2784 u120 120),(R Z6857 u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4314,(R (R Z7811 u64 64) u104 104),(R u72 Z285 72)⟩,⟨(R Z1249 u120 120),Z5468,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2212,Z6380,Z2212,Z2212⟩,⟨Z3042,Z7089,Z3042,Z3042⟩⟩,⟨⟨Z558,(R (R Z5061 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1486 93),Z5671,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6560,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,(R Z7282 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z957,(R (R Z5146 u14 14) u78 78),Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5998 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6696,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,(R Z7531 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4142 u14 14) u78 78),Z7736,(R u65 Z67 65)⟩,⟨Z1142,Z5357,Z1142,Z1142⟩,⟨Z1945,Z6198,Z1945,Z1945⟩,⟨(R u56 Z2850 56),Z6901,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4382,(R Z7847 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7138,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1502 29),(R Z5718 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6592,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3378,Z7336,Z3378,Z3378⟩⟩,⟨⟨Z986,(R (R Z5178 u14 14) u78 78),Z986,Z986⟩,⟨Z1773,(R Z6028 u64 64),Z1773,Z1773⟩,⟨(R u113 Z2603 113),(R Z6756 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,(R Z7551 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4171 u14 14) u78 78),Z7757,(R u65 Z115 65)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨(R u103 Z2022 103),Z6240,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,(R Z6970 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z391 72),Z4492,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1376,Z5588,Z1376,Z1376⟩,⟨(R u45 Z2298 45),Z6460,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),Z7202,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5102 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1557 29),Z5809,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z6624 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7372 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u28 Z1003 28),Z5230,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1820,(R Z6070 u104 104),Z1820,Z1820⟩,⟨(R u124 Z2668 124),(R Z6798 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3774,Z7588,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4256,(R Z7786 u64 64),(R u72 Z180 72)⟩,⟨(R u56 Z1208 56),Z5434,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2133 u106 106),Z6278,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2997 u106 106),Z7016,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4564 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5619,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2325 109),(R Z6492 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,Z7235,Z3259,Z3259⟩⟩,⟨⟨Z920,(R (R Z5122 u14 14) u78 78),Z920,Z920⟩,⟨(R u93 Z1595 93),Z5962,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7502,Z3591,Z3591⟩⟩,⟨⟨Z1034,(R Z5296 u106 106),Z1034,Z1034⟩,⟨Z1836,Z6114,Z1836,Z1836⟩,⟨(R u56 Z2747 56),Z6823,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3854,Z7643,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36765 ok36765)
