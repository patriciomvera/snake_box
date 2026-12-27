import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s38868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 8560181037701221892104) (lf 57349)) (node (lf 10478164980977407000588) (lf 1144008874291871788) (lf 8560181059691454447664) (lf 10478164980977407000588)) (node (lf 12953526425) (lf 123155906297886) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1130537656821645332) (lf 2056415) (lf 2056415))) (node (node (lf 13356032135) (lf 3244331) (lf 1153049057485979662) (lf 13356032135)) (node (lf 11879637157) (lf 954873083104755784) (lf 1153052362060709992) (lf 11879637157)) (node (lf 12819226783) (lf 7822284274044454305838) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1130504672546062372) (lf 1892547) (lf 1892547))) (node (node (lf 11745222791) (lf 3539297) (lf 91270471270436) (lf 11745222791)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964745) (lf 7896161332227578953792) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 101165472350264) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 900827138058944536) (lf 16375513176) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 100066027552796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 10403020812) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 1062977065811017832) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1153051256106614792) (lf 1335431)) (node (lf 855771350710796430) (lf 864790088998453300) (lf 891813887195267128) (lf 855771350710796430)) (node (lf 2056381) (lf 9371729710346070769708) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 137998776336406) (lf 1843421) (lf 1843421))) (node (node (lf 13490004101) (lf 3211577) (lf 6789194534027151147028) (lf 13490004101)) (node (lf 12416589961) (lf 17046986878) (lf 12416589961) (lf 12416589961)) (node (lf 1153027620231151800) (lf 9371909855430677545006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 140754334023716) (lf 7852564549) (lf 7852564549))) (node (node (lf 114358739894408) (lf 3408241) (lf 130853024677926) (lf 114358739894408)) (node (lf 97318524477583) (lf 109961363914776) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035271) (lf 123159664394326) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927727) (lf 1044942876092203076) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171548823) (lf 810737553593761820) (lf 1153012775078117412) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1071941932861472780) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1130538762775740532) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 1153012773467504652) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 878307492667850806) (lf 1062957271447437380) (lf 10773348927599370608674)) (node (lf 532541) (lf 105564659515436) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 11812429872) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 135249997512726) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 85772107743256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 123157382692916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1071947981182058534) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3375485) (lf 12348751928) (lf 29139004465171)) (node (lf 4362477615) (lf 6641539521041959993372) (lf 4362477615) (lf 4362477615)) (node (lf 15906463941) (lf 10402988040) (lf 15906463941) (lf 15906463941)) (node (lf 7449747505) (lf 1044943975603830854) (lf 7449747505) (lf 7449747505))) (node (node (lf 7896026205551422750854) (lf 810734798842003486) (lf 1098968476817227812) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 891797947900542990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248886969) (lf 108860778528776) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 96766553096206) (lf 2617319431)) (node (lf 56628540203047) (lf 1144014369366499382) (lf 8781713137456840015942) (lf 56628540203047)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 15838576667) (lf 843877) (lf 843877))) (node (node (lf 1155205) (lf 3424599) (lf 8707691947592964833302) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 6420241640352802766872) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118210990497927) (lf 123157516910646) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1044931880975925296) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283283) (lf 734172511369134104) (lf 13288276038) (lf 117110136283283)) (node (lf 12148170899) (lf 8264916049926136627228) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 137997836812296) (lf 1712329) (lf 1712329)) (node (lf 16577880243) (lf 1130533262801600592) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 783720904101576748) (lf 1071947978161979430) (lf 101715094446217)) (node (lf 106115288719541) (lf 100066161770526) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691760790363645214744) (lf 1130494775867523092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884563640382) (lf 792708307113869320) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 1153030365385375752) (lf 90119)) (node (lf 846763051944411276) (lf 900815587817930787) (lf 936845485422542896) (lf 846763051944411276)) (node (lf 516157) (lf 9371900839435329765406) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1130493676490096662) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143286557491204) (lf 3506477) (lf 96766955749396) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 963880284506996808) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238779568176) (lf 109962840309806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1130512369127571492) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3260771) (lf 114360215797796) (lf 783713206178758790)) (node (lf 26941189316623) (lf 7379517368183718068248) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 9371909865326282195008) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1071957876786708536) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 954852741401444376) (lf 135255500439656) (lf 47832447000599)) (node (lf 134702322573461) (lf 9371765730346996776988) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 1130494775330652172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390102) (lf 1099005862830047336) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 3293449) (lf 1152999579327774732) (lf 1597587)) (node (lf 8191210140077751713934) (lf 900827139937992756) (lf 1071957873766629432) (lf 8191210140077751713934)) (node (lf 2056383) (lf 98967589650476) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 1071941933532561430) (lf 1810589) (lf 1810589))) (node (node (lf 13490135177) (lf 3473723) (lf 1153051256911921172) (lf 13490135177)) (node (lf 828759099600830600) (lf 963886874261880899) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1597507) (lf 100067638165556) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 882796796832153638) (lf 16443580645) (lf 16443580645))) (node (node (lf 114361021595784) (lf 3195253) (lf 108863462883376) (lf 114361021595784)) (node (lf 131403384971407) (lf 116558433779736) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 9371909876321398472788) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452463) (lf 1071964473856475204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 900827138327379996) (lf 8560118002699601379364) (lf 100615985488019)) (node (lf 31339772698647) (lf 9371900838335818137628) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 140747891376140) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 1152999579059339272) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 1153030365653811212) (lf 11074084997)) (node (lf 11611185285) (lf 12214255651) (lf 8781695121958818873412) (lf 11611185285)) (node (lf 4094009373) (lf 9371810775139363586092) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 13153894427) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 9076536757075279380502) (lf 1206980094170578948)) (node (lf 11745452171) (lf 9371648634557661675544) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 8265105214304626065460) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 1107976778201088038) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3473789) (lf 134152767569976) (lf 46731190542357)) (node (lf 11879702701) (lf 7822131141761518780444) (lf 11879702701) (lf 11879702701)) (node (lf 15906513037) (lf 747682759421771784) (lf 15906513037) (lf 15906513037)) (node (lf 7047094321) (lf 1071965573368102982) (lf 7047094321) (lf 7047094321))) (node (node (lf 48929945346069) (lf 864777994370547742) (lf 8781713118765142343716) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 1044920335231418382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135256306679992) (lf 129751499767816) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 17181032462) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 12886237248) (lf 1044949469739286608) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 7822230230848925761582) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 16846274670) (lf 843843) (lf 843843))) (node (node (lf 95118293049477) (lf 3277145) (lf 891795195497594902) (lf 95118293049477)) (node (lf 130303739125925) (lf 7379472332187444281368) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035937878814244998) (lf 9371900852629469298742) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 1071953478740197424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 134153707094086) (lf 99516071190661)) (node (lf 16308920467) (lf 7084333436405832597532) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 1071941932593037320) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 1130538760359821392) (lf 7852679221) (lf 7852679221))) (node (node (lf 828746454143238280) (lf 819749701120606252) (lf 1153051258119880742) (lf 828746454143238280)) (node (lf 12953526455) (lf 7379562407478526738462) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 1130511268542185492) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 7674674271766769500168) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 1044909887320686600) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 11678277678) (lf 1107982273275953200) (lf 8117414155484147122316)) (node (lf 516139) (lf 6641611587432091074604) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1130500273559961622) (lf 1810525) (lf 1810525))) (node (node (lf 1188989885655097348) (lf 3391797) (lf 114359142055956) (lf 1188989885655097348)) (node (lf 15637880999) (lf 14228414548) (lf 15637880999) (lf 15637880999)) (node (lf 1441187619047669808) (lf 116559910174766) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069))) (node (node (lf 11879440521) (lf 3424615) (lf 130852890460196) (lf 11879440521)) (node (lf 61026049810471) (lf 8264961083723387158552) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 892973) (lf 1130538758749208632) (lf 892973) (lf 892973))) (node (node (lf 47830836371463) (lf 1008889885857439768) (lf 135255768875116) (lf 47830836371463)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 891797947766325260) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086115580952630) (lf 1130534364192292972) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 96766418878476) (lf 1409359877)) (node (lf 352291) (lf 954862082686738484) (lf 8707755023276515573828) (lf 352291)) (node (lf 1400987) (lf 9371756731943835041836) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1130538756467507222) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3375425) (lf 101165136543766) (lf 1006739467)) (node (lf 1044936280432230536) (lf 1144031964036055126) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 680003) (lf 7822284277342989189172) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 936839992360697894) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3162487) (lf 129754184122416) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 7896161310237346398232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 138005084799003) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139654017663150) (lf 1107993270875504708) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118208171532423) (lf 954852741669879836) (lf 882795692824231972) (lf 118208171532423)) (node (lf 65424633258007) (lf 6420241643651337650206) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 738675560569667598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896681) (lf 6124994647185017716744) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 1153051256375050252) (lf 13221601413)) (node (lf 15369281669) (lf 954863187500105782) (lf 8560226107782356140102) (lf 15369281669)) (node (lf 12953559213) (lf 9371846803936382615596) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 13288824902) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10537246859) (lf 3375433) (lf 7305703369191469744150) (lf 10537246859)) (node (lf 1417261) (lf 6715326495137909162008) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130504673351368752) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3383707) (lf 114362363281476) (lf 46732801187861)) (node (lf 12953460909) (lf 6420241642551826022428) (lf 12953460909) (lf 12953460909)) (node (lf 990906280788394124) (lf 1130504670667014152) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1657385142991847472) (lf 1107994370387132486) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 31337759285257) (lf 13087522846) (lf 1153018272770555942) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 9371729702649489375262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1130534357884059662) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056435) (lf 1153011673687425032) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9076545759876487626766) (lf 9597689991)) (node (lf 11745419399) (lf 954868679756505152) (lf 1153055658985029712) (lf 11745419399)) (node (lf 8523341855) (lf 7379517380278345973806) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 2097179) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3440987) (lf 8781587010278994346006) (lf 1171471)) (node (lf 130304812916909) (lf 8264916047727113371672) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908967) (lf 1130538758212337712) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670533) (lf 810731500307120152) (lf 127557308317776) (lf 117108525670533)) (node (lf 64325255864371) (lf 7895990175650529263644) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1107970729612066824) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 138004279394392) (lf 16443662549) (lf 16443662549))) (node (node (lf 253979) (lf 900814494413422636) (lf 8707691961886615994416) (lf 253979)) (node (lf 1515703) (lf 8265006123018195828766) (lf 1515703) (lf 1515703)) (node (lf 12765570287955020955674) (lf 1130517865612050452) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140203773386943) (lf 882780299661443080) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 3375365) (lf 140746615881736) (lf 1335429)) (node (lf 10551960965571011592206) (lf 1144009973803499566) (lf 1153051258790969392) (lf 10551960965571011592206)) (node (lf 1564861) (lf 95669054717996) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 891797948437413910) (lf 761941) (lf 761941))) (node (node (lf 10268778631) (lf 3424567) (lf 130851816718356) (lf 10268778631)) (node (lf 15637815461) (lf 14362894422) (lf 15637815461) (lf 15637815461)) (node (lf 141300197728441) (lf 7896161322331974303790) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 1098968479434702884) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026907785) (lf 3309929) (lf 107763280150566) (lf 14026907785)) (node (lf 91277957880799342247591950) (lf 7822284261949826400280) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 99135164195684672269221896) (lf 9371954905720602493000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307833233580) (lf 936856485035114564) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 100615582834835) (lf 734173611149213724) (lf 17181818990) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 8265042150715703230492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 137998105247756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783975) (lf 1130537662861443182) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 17181016076) (lf 2483134469)) (node (lf 1400995) (lf 1008905283517022260) (lf 936856480538820676) (lf 1400995)) (node (lf 1548349) (lf 7896026213243641315372) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 16845668388) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3522881) (lf 10067050518) (lf 9597722763)) (node (lf 3020251147) (lf 6346382606463792283672) (lf 3020251147) (lf 3020251147)) (node (lf 1728707) (lf 7896107282434980642868) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3342711) (lf 17181311024) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 9371909843336049639448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1486246156182241290) (lf 1130481580922486792) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7449976913) (lf 936857584546742342) (lf 7449976913) (lf 7449976913))) (node (node (lf 7895918115861830975622) (lf 1144000075715338268) (lf 1153030367264423972) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 7379472335485979164702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 792718756098211854) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577798329) (lf 1153003977105915912) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 9076473702282449567758) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 963877534855512118) (lf 1098987168514900038) (lf 125906229436549)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 1269848) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10537246859) (lf 3391829) (lf 1153018271696814102) (lf 10537246859)) (node (lf 59926672416805) (lf 7822131139562495524888) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 7896107283534492270646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 1130512369932877872) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190675) (lf 3506559) (lf 134153572876356) (lf 99516071190675)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 1062970472298741900) (lf 1130512367248523272) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16577896691) (lf 138002668650576) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 1008895937332641822) (lf 8781541983078813581350) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 7822230222052832739358) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 140754333843470) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914457788476) (lf 6789194527430081380360) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 882783598196326414) (lf 11208351879)) (node (lf 15503515783) (lf 13422362659) (lf 140753326932056) (lf 15503515783)) (node (lf 17114341567) (lf 8264961095818015064110) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163))) (node (node (lf 1215997189164187654) (lf 3375457) (lf 8781695096670051434518) (lf 1215997189164187654)) (node (lf 6936768500368374268044) (lf 95667712540696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852103) (lf 116561118134336) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 1130511270958104632) (lf 1925227) (lf 1925227))) (node (node (lf 7822122132367603810436) (lf 864780748853870616) (lf 17181573200) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 98966515908636) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610195) (lf 698136016963354636) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443416757) (lf 138005084799064) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269907) (lf 963864884028997667) (lf 882802289893998640) (lf 1269907)) (node (lf 12953526453) (lf 7896107270340352737310) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1062934734143586324) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 9002893888271801679880) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 141304291655872) (lf 8707754990291166740488) (lf 90117)) (node (lf 10478164998020038606868) (lf 810743601377476654) (lf 8781541988576371720240) (lf 10478164998020038606868)) (node (lf 1581241) (lf 139648580960286) (lf 1581241) (lf 1581241)) (node (lf 1826971) (lf 1130538756333289492) (lf 1826971) (lf 1826971))) (node (node (lf 7305658333200028598407) (lf 3375405) (lf 82473304375316) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 954873077803057219) (lf 9003083094431732973676) (lf 12416508069)) (node (lf 17114325167) (lf 7896071250339426730030) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 882795697320525860) (lf 1892515) (lf 1892515))) (node (node (lf 11745353871) (lf 3162467) (lf 96768029491236) (lf 11745353871)) (node (lf 8707709976289488437388) (lf 98966247473176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 8265096213702441074752) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 138001058037816) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 10939990040) (lf 16509747288) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7822239228152575868956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 738675560435449868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975260727) (lf 1130533264412213352) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1153052355618258952) (lf 1597575)) (node (lf 999886538786652302) (lf 878307492533633076) (lf 9076689898154307928120) (lf 999886538786652302)) (node (lf 1564851) (lf 6715425585324827770924) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1044920335768289302) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268778629) (lf 3277113) (lf 792714904183635988) (lf 10268778629)) (node (lf 15637881009) (lf 17046683715) (lf 15637881009) (lf 15637881009)) (node (lf 1153027620231151792) (lf 9371954891426951331886) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 792724804284579878) (lf 7852564517) (lf 7852564517))) (node (node (lf 936845489046913160) (lf 3457393) (lf 135251071254566) (lf 936845489046913160)) (node (lf 131403519221927) (lf 7822320290746845429784) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 139652339056726) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 1130531062973005892) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834823) (lf 819744752848519196) (lf 6789194542823244169252) (lf 100615582834823)) (node (lf 1499191) (lf 139648446742556) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1130534357749841932) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 140753864188020) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 78582687194285503361908741) (lf 3277077) (lf 792710506137124876) (lf 78582687194285503361908741)) (node (lf 10773348923200854310916) (lf 900819991971561526) (lf 1071964470836396100) (lf 10773348923200854310916)) (node (lf 4094074925) (lf 7822284272944942678060) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 16845766704) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3293509) (lf 17181098006) (lf 1155085)) (node (lf 11745468587) (lf 7822122132363240767512) (lf 11745468587) (lf 11745468587)) (node (lf 11953940565910645915652) (lf 139650057355316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190509587) (lf 3391869) (lf 127555697705016) (lf 46731190509587)) (node (lf 4362477613) (lf 7084261378811794538524) (lf 4362477613) (lf 4362477613)) (node (lf 14832771269) (lf 16845438984) (lf 14832771269) (lf 14832771269)) (node (lf 7315726417) (lf 1130531063107223622) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253401) (lf 819744752982736926) (lf 1107975676206186532) (lf 1253401)) (node (lf 100617327796375) (lf 9371720695450234617886) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 936833944174329870) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134952) (lf 114358336749576) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 129751902421006) (lf 4764803079)) (node (lf 56628003266567) (lf 900825483422752832) (lf 1153051260267364422) (lf 56628003266567)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 15838961772) (lf 827459) (lf 827459))) (node (node (lf 11611119757) (lf 3490135) (lf 9076626829067826954262) (lf 11611119757)) (node (lf 90673421238059478307651596) (lf 6641602569237720039448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023044231) (lf 139650191573046) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 1130531061630828592) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657349) (lf 702645109250031640) (lf 127556637229126) (lf 86321931657349)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 1843409) (lf 1130531058946473992) (lf 1843409) (lf 1843409)) (node (lf 9224480056519836713138) (lf 1071971070926241872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 810742494416699427) (lf 1098969576328855590) (lf 828746454143238280)) (node (lf 12416639157) (lf 7822239229252087496734) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438467608) (lf 1130500273425743892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884563509310) (lf 8560081958509419560968) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 936823495189987336) (lf 548871)) (node (lf 990878240020267148) (lf 900815593925050414) (lf 1062946276331159600) (lf 990878240020267148)) (node (lf 499755) (lf 8265105202209998159902) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 747682760361295894) (lf 2056395) (lf 2056395))) (node (node (lf 1188989884648439812) (lf 3359023) (lf 101165002326036) (lf 1188989884648439812)) (node (lf 11879637129) (lf 1008916274136809507) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 7896107279136445759534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 90170356072484) (lf 1990851) (lf 1990851))) (node (node (lf 9597722761) (lf 3309923) (lf 11006574628) (lf 9597722761)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745221) (lf 9371954901322555981888) (lf 57730333745221) (lf 57730333745221)) (node (lf 893035) (lf 1130534360702631992) (lf 893035) (lf 893035))) (node (node (lf 30238650327059) (lf 954846689523949592) (lf 17181769832) (lf 30238650327059)) (node (lf 101716973625493) (lf 105563585773596) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 792718755963994124) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390070) (lf 1130537662458789992) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 6789077436038792790028) (lf 7158066364012550996100)) (node (lf 1335331) (lf 12080930868) (lf 1107986671322464312) (lf 1335331)) (node (lf 1466539) (lf 7822230229749414133804) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911))) (node (node (lf 1646729) (lf 3506491) (lf 1153055654958497812) (lf 1646729)) (node (lf 1044936280432230564) (lf 1008922875703066708) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 565315) (lf 7822239241346715402292) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3228021) (lf 114361021104176) (lf 1543675923)) (node (lf 131404458746023) (lf 117657945423896) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654017663206) (lf 1130534361507938372) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118208171532435) (lf 10940022812) (lf 8707691955289546227748) (lf 118208171532435)) (node (lf 65424767508519) (lf 8265105201110486532124) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 140754333827084) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 81372987424776) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 1062926485121859596) (lf 13221568645)) (node (lf 15369347237) (lf 12215148598) (lf 1153052359644790852) (lf 15369347237)) (node (lf 499757) (lf 109962706092076) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 13154607172) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1206988890263601156) (lf 3260743) (lf 6494001593950499291158) (lf 1206988890263601156)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 15369674949) (lf 9371909858729212428340) (lf 15369674949) (lf 15369674949)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3506557) (lf 135252279214136) (lf 46732801155093)) (node (lf 12953460911) (lf 7895918118056491204636) (lf 12953460911) (lf 12953460911)) (node (lf 15906611397) (lf 1130494775062216712) (lf 15906611397) (lf 15906611397)) (node (lf 1657385143260479568) (lf 1130534361642156102) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 31337759301641) (lf 900806791725080606) (lf 6789194543922755797030) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 7822203200455068467230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1062934733740933134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036600) (lf 130851011411976) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 738668410120208398) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 12885450816) (lf 1071971067906162768) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 7896017207143898185774) (lf 8523341879) (lf 8523341879)) (node (lf 876611) (lf 16509747227) (lf 876611) (lf 876611))) (node (node (lf 10537246853) (lf 3342681) (lf 8781541974282720559126) (lf 10537246853)) (node (lf 97318390243469) (lf 94568200896536) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 8265105215404137693238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130534360165761072) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 774702703288090648) (lf 135253218738246) (lf 117108257235077)) (node (lf 8929043885775664726162) (lf 7379481341585722294300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 1130534357481406472) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 140751448268880) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640520) (lf 864785690750451747) (lf 7231952435987167510576) (lf 101165338640520)) (node (lf 106115288719513) (lf 105563719991326) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 891797948303196180) (lf 761883) (lf 761883)) (node (lf 141304358953151) (lf 828737104132898824) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1062924286098604040) (lf 1106053)) (node (lf 1302559) (lf 13087653934) (lf 140749300236336) (lf 1302559)) (node (lf 516123) (lf 6715398563727063498796) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 1130504671606538262) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778631) (lf 3424565) (lf 9932832788) (lf 10268778631)) (node (lf 15637733513) (lf 14227767363) (lf 15637733513) (lf 15637733513)) (node (lf 1441187618913452080) (lf 117659421818926) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 1130533259848810532) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026924169) (lf 3178857) (lf 135250937036836) (lf 14026924169)) (node (lf 61026049810447) (lf 9371765728147973521432) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 140749837656120) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 1143997876691820568) (lf 17181802604) (lf 47832447049751)) (node (lf 134702859460757) (lf 9371810766343270563868) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 1130512367516958732) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1099008061853302892) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 9395961868) (lf 2483101701)) (node (lf 417827) (lf 963869287243235380) (lf 8781541999571487998020) (lf 417827)) (node (lf 2056363) (lf 7084369473998944649260) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 140747891458070) (lf 8523604055) (lf 8523604055))) (node (node (lf 2885787659) (lf 3408193) (lf 107762206408726) (lf 2885787659)) (node (lf 1044936280432214152) (lf 1144031961552699459) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1130517866820010022) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3211639) (lf 130853695766576) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 8265096191712208519192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 138005219033115) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017630382) (lf 1130538759554515012) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118209782210711) (lf 954848888547205148) (lf 1153029267752779812) (lf 118209782210711)) (node (lf 65425170161703) (lf 6641602572536254922782) (lf 65425170161703) (lf 65425170161703)) (node (lf 103366625961301253300994070) (lf 1130493675953225742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896633) (lf 7305586267904576503816) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 1153055654421626892) (lf 11074183301)) (node (lf 99517413499013) (lf 954863182198366262) (lf 1153035867104346182) (lf 99517413499013)) (node (lf 12953559197) (lf 116559775957036) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 16845946950) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11610988683) (lf 3244363) (lf 792716003695263766) (lf 11610988683)) (node (lf 24741897609229) (lf 7084261376612771282968) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687883271) (lf 8265006136212335362102) (lf 56630687883271) (lf 56630687883271)) (node (lf 108203214782563847118569510) (lf 882802294390292528) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 13154058308) (lf 83418980732527781374738436)) (node (lf 1450157) (lf 6641602571436743295004) (lf 1450157) (lf 1450157)) (node (lf 1062963874826322060) (lf 882790748243132424) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1657384043480219696) (lf 1130538759688732742) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 48929945329673) (lf 954852741804097566) (lf 828753596807315494) (lf 48929945329673)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1107970730014720014) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 7305658325498614562824) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1153012773601722382) (lf 10134560903)) (node (lf 15503581351) (lf 963875879145463872) (lf 1071984262045827160) (lf 15503581351)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 2097307) (lf 1892581) (lf 1892581))) (node (node (lf 25840603750411) (lf 3490139) (lf 1153035863883120662) (lf 25840603750411)) (node (lf 130304812884133) (lf 9371720692151699734552) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964805) (lf 7822320312737077985344) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 140749299908635) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136348821) (lf 819744752580083736) (lf 129756331606096) (lf 117110136348821)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 1130538755527983112) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 138004547862616) (lf 16443662517) (lf 16443662517))) (node (node (lf 221203) (lf 11544059948) (lf 9076626843361478115376) (lf 221203)) (node (lf 12416639129) (lf 9371810767442782191646) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 85222083985428) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 8560172030501967134728) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8781695088973470040072) (lf 1597573)) (node (lf 10551960982613777399830) (lf 819754099167117364) (lf 1153052358302613552) (lf 10551960982613777399830)) (node (lf 1548467) (lf 7822203208151649861676) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370119) (lf 3506487) (lf 134150351650836) (lf 110511187370119)) (node (lf 12416491657) (lf 15033720928) (lf 12416491657) (lf 12416491657)) (node (lf 141300197695665) (lf 8265096203806836424750) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117))) (node (node (lf 14027202701) (lf 3342697) (lf 114360350015526) (lf 14027202701)) (node (lf 91277957943850287122169870) (lf 7896071238244798824472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 117661971955796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1130517868833275972) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 711654507528044572) (lf 135256305746036) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 9371846795140289593372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1044920335097200652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 1108016360619688046) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630618117) (lf 3326223) (lf 6789140486433576091660) (lf 4630618117)) (node (lf 1466531) (lf 1144013272338382900) (lf 8560226106682844512324) (lf 1466531)) (node (lf 4362575925) (lf 8264961094718503436332) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 11141341222) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3547567) (lf 127553416003606) (lf 13624254603)) (node (lf 7181017131) (lf 6715317487938654404632) (lf 7181017131) (lf 7181017131)) (node (lf 1613893) (lf 9371846808334429126708) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1130531060959739942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 107764488110136) (lf 7748434236364146507923)) (node (lf 1450033) (lf 9371954879332323426328) (lf 1450033) (lf 1450033)) (node (lf 1925323) (lf 698139315229851656) (lf 1925323) (lf 1925323)) (node (lf 7449976881) (lf 1130517868967493702) (lf 7449976881) (lf 7449976881))) (node (node (lf 7896026205551489900690) (lf 774708756708950046) (lf 1044925280483475492) (lf 7896026205551489900690)) (node (lf 93696104730988573316399126) (lf 94568603549726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 828747553117241358) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985321) (lf 96766150443016) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1153003977508569102) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1008906378532012067) (lf 140750776631366) (lf 8412526040113556504708)) (node (lf 864795044384964764) (lf 7896161321232462676012) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589668572) (lf 2056280) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11610988683) (lf 3424597) (lf 7305739397988488773654) (lf 11610988683)) (node (lf 59926672416781) (lf 7895918115857467949080) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 8265042165009354391606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 936845489918836784) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 3539327) (lf 135253084520516) (lf 117108257235091)) (node (lf 3691421747) (lf 94568469331996) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 936833943771676680) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1044949473161969744) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560988180) (lf 1144003926154002462) (lf 1153030367398641702) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 7896017198347805163550) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 10403086356) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711431637323710524) (lf 7231916385199915925512) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 1153029266276384782) (lf 13355835527)) (node (lf 100617059360903) (lf 13423108168) (lf 1108016358136594520) (lf 100617059360903)) (node (lf 12819292335) (lf 9371765740242601426990) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 792723704772952100) (lf 1876131) (lf 1876131))) (node (node (lf 10671480971) (lf 3408225) (lf 1153049058022850582) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 7822203197156533583896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 117660629778496) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 891813891691561016) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 864774695835664408) (lf 15570108504) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 7822230220953321111580) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 698139315498287116) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 138005219033176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269899) (lf 963864884029186092) (lf 8560172052492199690288) (lf 1269899)) (node (lf 12416622745) (lf 9371846796239801221150) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 1130533258775068692) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 1153029265873731592) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8781541966586139164680) (lf 155653)) (node (lf 10478164998020038606860) (lf 819750800632234030) (lf 9076689893756261417008) (lf 10478164998020038606860)) (node (lf 12953526425) (lf 7896161313535881281566) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 140754333892628) (lf 1728715) (lf 1728715))) (node (node (lf 1122313) (lf 3391789) (lf 6493929535256949604372) (lf 1122313)) (node (lf 11208532105) (lf 954873085252239432) (lf 11208532105) (lf 11208532105)) (node (lf 17114325151) (lf 8265006131814288850990) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1130511269615927332) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3195235) (lf 101166076067876) (lf 96217938911371)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 9371900858127027437632) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 1130531062167699512) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650343447) (lf 10201096216) (lf 2097240) (lf 30238650343447)) (node (lf 99517816152213) (lf 7896026204447548293148) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1130493675819008012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975162455) (lf 1071984265065775208) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1204363) (lf 3178761) (lf 1153055654153191432) (lf 1204363)) (node (lf 999903581552459926) (lf 900818892459933748) (lf 936849883469054008) (lf 999903581552459926)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 1810645) (lf 1130531059885998102) (lf 1810645) (lf 1810645))) (node (node (lf 110511187370117) (lf 3359035) (lf 1153035863748902932) (lf 110511187370117)) (node (lf 15637815433) (lf 17047249022) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620231119024) (lf 7084369478396991160372) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 1130500274633703462) (lf 6778560549) (lf 6778560549))) (node (node (lf 114361021612172) (lf 3482023) (lf 17181229094) (lf 114361021612172)) (node (lf 131404458762415) (lf 7896107267041817853976) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 139653010145376) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 1062957274601717828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118207768879239) (lf 819740898585133084) (lf 792723700276658212) (lf 118207768879239)) (node (lf 31339772796967) (lf 7896161312436369653788) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 1130537656284774412) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 140754334679156) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9463472261) (lf 3293461) (lf 1153018271025725452) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 900819985864613942) (lf 1098986069003272260) (lf 10773348927598900822020)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 12349300792) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 24740957888523) (lf 3342661) (lf 6125057705276382412822) (lf 24740957888523)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 11611234443) (lf 11611234443)) (node (lf 14295834821) (lf 8265096207105371308084) (lf 14295834821) (lf 14295834821)) (node (lf 7047274535) (lf 1098969578946330662) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496389) (lf 3416479) (lf 129754720993336) (lf 15944596496389)) (node (lf 11879702701) (lf 7379409283991684235292) (lf 11879702701) (lf 11879702701)) (node (lf 15906513093) (lf 738675560167014408) (lf 15906513093) (lf 15906513093)) (node (lf 7315726385) (lf 1062958374113345606) (lf 7315726385) (lf 7315726385))) (node (node (lf 13745439023113) (lf 819741998096760862) (lf 140748494929956) (lf 13745439023113)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 85221681332238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153056760913526968) (lf 9127526408) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1543626759) (lf 3522847) (lf 130851414065166) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 900827140743299136) (lf 1153052359779008582) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 827427) (lf 16846258284) (lf 827427) (lf 827427))) (node (node (lf 1286285) (lf 3539287) (lf 1153022669743390742) (lf 1286285)) (node (lf 90673421238059478307602444) (lf 6715389545532692463640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575462789314) (lf 7896161326730020814902) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781927) (lf 1062946279485440048) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339658901) (lf 734173610880778264) (lf 129755660517446) (lf 99516339658901)) (node (lf 12282388627) (lf 6641611578635998052380) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1062934733338279944) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 1130534362313244752) (lf 2007157) (lf 2007157))) (node (node (lf 84122707067016) (lf 810742501865848876) (lf 1107976775717814310) (lf 84122707067016)) (node (lf 101717107974297) (lf 8264961087021922041886) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210304249880) (lf 1130504671472320532) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1720444884026638398) (lf 1153018270757289992) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 548875) (lf 3227907) (lf 8560226073697495678984) (lf 548875)) (node (lf 990895282651873428) (lf 900815587818102830) (lf 1071953475720118320) (lf 990895282651873428)) (node (lf 499739) (lf 9371909846634584522782) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1130494776001740822) (lf 1663131) (lf 1663131))) (node (node (lf 9740205143286557491204) (lf 3457327) (lf 107762072190996) (lf 9740205143286557491204)) (node (lf 15637815463) (lf 1144024264971190339) (lf 15637815463) (lf 15637815463)) (node (lf 1441187619047702584) (lf 8265042160611307880494) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 137999715860516) (lf 1990819) (lf 1990819))) (node (node (lf 11879440525) (lf 3342691) (lf 127554355527716) (lf 11879440525)) (node (lf 61026184060943) (lf 7822239225953552613400) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166948361) (lf 116561655005256) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 1130537659237564472) (lf 7315742765) (lf 7315742765))) (node (node (lf 47830836371475) (lf 963859940656201752) (lf 130857722298476) (lf 47830836371475)) (node (lf 134702591025317) (lf 7822284264148849655836) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 828747552983023628) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 1108013062084804712) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1153003977374351372) (lf 1089541)) (node (lf 303139) (lf 12080144436) (lf 8781713129760258621496) (lf 303139)) (node (lf 1466523) (lf 7896017206044386557996) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1098963531296833558) (lf 6510338135) (lf 6510338135))) (node (node (lf 13490135177) (lf 3522875) (lf 90170020102166) (lf 13490135177)) (node (lf 1044931881714614408) (lf 1144030864524427348) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 581699) (lf 8264961099116549947444) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 891803996086911014) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422724115) (lf 3277173) (lf 11811881008) (lf 3422724115)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 9371954913417183887446) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1144045712696983726) (lf 1098986071620747332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 10469531676) (lf 9076626836764408348708) (lf 118209782145171)) (node (lf 65424767508503) (lf 9371909845535072895004) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 1130485979371716622) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 1153002877594271752) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 140746884317196) (lf 10000375941)) (node (lf 12148056197) (lf 12214362166) (lf 1153055658179723332) (lf 12148056197)) (node (lf 499741) (lf 7822320301741961707564) (lf 499741) (lf 499741)) (node (lf 1585320401457348696) (lf 16845930564) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1206988891270258698) (lf 3293511) (lf 7305658333195195957270) (lf 1206988891270258698)) (node (lf 15771984011) (lf 6420178589958019465240) (lf 15771984011) (lf 15771984011)) (node (lf 14295801989) (lf 9371954894725486215220) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 140748629696550) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 3539325) (lf 17181376568) (lf 29139004465157)) (node (lf 1450159) (lf 8264852999531353325596) (lf 1450159) (lf 1450159)) (node (lf 15906414733) (lf 1130500272620437512) (lf 15906414733) (lf 15906414733)) (node (lf 1657385143260479536) (lf 1098987171132375110) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 48929945346057) (lf 10940039198) (lf 792724799788285990) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 7895990176750040891422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1130533258372415502) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753864818872) (lf 135249057988616) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 6789149494732342476814) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 13087801408) (lf 140751447720016) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 8264952088618760306734) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 16510050422) (lf 942147) (lf 942147))) (node (node (lf 11610988677) (lf 3359067) (lf 1153030366324899862) (lf 11610988677)) (node (lf 130304007577765) (lf 7822194189957278826520) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 9371909859828724056118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760200) (lf 1130537658700693552) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136316053) (lf 783715955561054232) (lf 17181491270) (lf 117110136316053)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1098963530357309448) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 140754334384208) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338624136) (lf 864785697394393132) (lf 7305739412282139934768) (lf 101165338624136)) (node (lf 12953526455) (lf 7822284265248361283614) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 1130512368053829652) (lf 778323) (lf 778323)) (node (lf 141304358887647) (lf 1153022668803866632) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1071931485487562760) (lf 1138821)) (node (lf 52228882882575) (lf 1008901980485435427) (lf 1153049059767681072) (lf 52228882882575)) (node (lf 417835) (lf 7084333445201925619756) (lf 417835) (lf 417835)) (node (lf 794717) (lf 882790749182656534) (lf 794717) (lf 794717))) (node (node (lf 1122439) (lf 3359031) (lf 127553281785876) (lf 1122439)) (node (lf 12416589989) (lf 14228676692) (lf 12416589989) (lf 12416589989)) (node (lf 141300197744825) (lf 123156980039726) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 14027202703) (lf 3211625) (lf 17181212708) (lf 14027202703)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 7896161336625625464904) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 891820488761327684) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546404981246148614) (lf 1144003925751349272) (lf 134156391448686) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 936833944040112140) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 1130537662727225452) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 129751768203276) (lf 4630585349)) (node (lf 1351843) (lf 963869282075697204) (lf 9002902928456405270596) (lf 1351843)) (node (lf 2056347) (lf 100067101294636) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 140754333909014) (lf 6376054815) (lf 6376054815))) (node (node (lf 2885804043) (lf 3473729) (lf 108861718052886) (lf 2885804043)) (node (lf 1400875) (lf 1144037461594194016) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 9371810779537410097204) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 91269867700262) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 3252619) (lf 134152230699056) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 9371900836136794882072) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 698134917183275016) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 140750642962500) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145159) (lf 963856087936163868) (lf 891802892078989348) (lf 118209782145159)) (node (lf 65424633159703) (lf 6715389548831227346974) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 747682759824424974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001705) (lf 7674521149379438624776) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 6124994650483552600078) (lf 13221666949)) (node (lf 125906229502117) (lf 963870386754863158) (lf 1044943972181147718) (lf 125906229502117)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 13959913552) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155211) (lf 3342667) (lf 8707655918795945803798) (lf 1155211)) (node (lf 59926403964965) (lf 7379409281792660979736) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504451858498) (lf 9371810780636921724982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1130511270421233712) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 127556503011396) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 6715389547731715719196) (lf 12953460909) (lf 12953460909)) (node (lf 1062970472298791052) (lf 1130511267736879112) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7986913395) (lf 140754334302278) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 954849988058832926) (lf 882796792335859750) (lf 48932092846101)) (node (lf 35737953558581) (lf 7379508364282998194206) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 1130538755930636302) (lf 53332287348761) (lf 53332287348761)) (node (lf 208914994790460) (lf 8781397851398063046664) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 792711605648752654) (lf 13355786375)) (node (lf 12282290311) (lf 1144019869408149568) (lf 1071986461069115480) (lf 12282290311)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 2097403) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750407) (lf 3539291) (lf 1071939182068957206) (lf 25840603750407)) (node (lf 130303739076749) (lf 7084333434206809341976) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 140749300785200) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283269) (lf 819738699561877528) (lf 130855843250256) (lf 117110136283269)) (node (lf 64324987412501) (lf 9371729701549977747484) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 140747891343368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 130849266401307) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286299) (lf 13087637548) (lf 7305793455477668479024) (lf 1286299)) (node (lf 12953526453) (lf 109961766567966) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 137998642118676) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 8707745983091911983112) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1153049057083326472) (lf 1138823)) (node (lf 10551960982613777399822) (lf 864790088797028387) (lf 882806687940509752) (lf 10551960982613777399822)) (node (lf 1548459) (lf 7895990184446622285868) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 936833944711200790) (lf 761885) (lf 761885))) (node (node (lf 10268778629) (lf 3522871) (lf 135249863294996) (lf 10268778629)) (node (lf 15637880997) (lf 15033172035) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 9371900848231422787630) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1130538757407031332) (lf 7315693637) (lf 7315693637))) (node (node (lf 14027202697) (lf 3285391) (lf 11140792358) (lf 14027202697)) (node (lf 91277957943850287122137102) (lf 8265006119719660945432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960495) (lf 107762542116932) (lf 7449960495) (lf 7449960495))) (node (node (lf 87421443301511) (lf 774708756574732316) (lf 17181884534) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1062934733606715404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1130538762373087342) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 3490067) (lf 738667310608580620) (lf 2483200005)) (node (lf 1351717) (lf 1144013269854871604) (lf 1153035866970128452) (lf 1351717)) (node (lf 4362575917) (lf 9371765739143089799212) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 16845684774) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3178821) (lf 129752439291926) (lf 11476787339)) (node (lf 3154468875) (lf 7084252369413516525592) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565910847266882) (lf 116560312827956) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3187075) (lf 108863999754296) (lf 1220629)) (node (lf 35737416622125) (lf 6346391615862070296604) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663115) (lf 1130484879457419272) (lf 1663115) (lf 1663115)) (node (lf 7449944145) (lf 108862053744710) (lf 7449944145) (lf 7449944145))) (node (node (lf 7896026202252887867526) (lf 783715955963707422) (lf 1062939679261392932) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 7822194193255813709854) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 882790748645785614) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248985273) (lf 101164197019656) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 90169483231246) (lf 1006706695)) (node (lf 1368103) (lf 1008906383028650038) (lf 8781695123058330501190) (lf 1368103)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 15570526312) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 10537246853) (lf 3359063) (lf 7674674279463350894614) (lf 10537246853)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 9371846809433940754486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 1130517867491098672) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626131) (lf 98966985793588) (lf 17181474884) (lf 99516339626131)) (node (lf 92487031301390908245950482) (lf 7822194192156302082076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223433) (lf 1130517864806744072) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1130531063778312272) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 1144001175226966046) (lf 1153035864956862502) (lf 84122774184073)) (node (lf 1405154423445291032) (lf 8264952079822667284510) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48933972287513) (lf 1130493676355878932) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089087) (lf 7305703361494888349704) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 1071934784022446094) (lf 11208417415)) (node (lf 127005875364007) (lf 13422362691) (lf 140753461166168) (lf 127005875364007)) (node (lf 12819292319) (lf 7379562416274619760686) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1130500274499485732) (lf 1925351) (lf 1925351))) (node (node (lf 11745222795) (lf 3490145) (lf 1153051257046138902) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 7895990173451506008088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 123158187999296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 900809545872900120) (lf 15838576728) (lf 7822230218758660702340)) (node (lf 64325524299813) (lf 8264952078723155656732) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 17181139032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286173) (lf 1008900880973791267) (lf 8781532981377116962864) (lf 1286173)) (node (lf 1515701) (lf 116558836432926) (lf 1515701) (lf 1515701)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 7674737322161552801800) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 9002902895471056437256) (lf 548869)) (node (lf 85837127663780156267462668) (lf 864786796906020910) (lf 1153030368069730352) (lf 85837127663780156267462668)) (node (lf 1515673) (lf 8265096195010743402526) (lf 1515673) (lf 1515673)) (node (lf 2056403) (lf 16845553686) (lf 2056403) (lf 2056403))) (node (node (lf 1188963496369373188) (lf 3457325) (lf 90169885884436) (lf 1188963496369373188)) (node (lf 15637733541) (lf 963880277192015939) (lf 15637733541) (lf 15637733541)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 891802896575283236) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3228003) (lf 108862657576996) (lf 96217938911367)) (node (lf 26941189349415) (lf 8264952076524132401176) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874309) (lf 8265105220901695832128) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 1130533261190987832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836387863) (lf 13087473688) (lf 130857453863016) (lf 47830836387863)) (node (lf 134702322573477) (lf 8264961085922410414108) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 747682759690207244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335443) (lf 3211529) (lf 639588118806249484) (lf 1335443)) (node (lf 999903581552459918) (lf 900818886352986164) (lf 1062950674377670712) (lf 999903581552459918)) (node (lf 1564827) (lf 7379508371979579588652) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1130533258909286422) (lf 14832803997) (lf 14832803997))) (node (node (lf 1253513) (lf 3391803) (lf 140747421188116) (lf 1253513)) (node (lf 15637880969) (lf 963886879429279828) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620096901296) (lf 7379517383576880857140) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021612168) (lf 3178869) (lf 101166881374256) (lf 114361021612168)) (node (lf 131403519221903) (lf 9371846792941266337816) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 8265105231896812109908) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773485231) (lf 1130533261996294212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782161559) (lf 864780749122306076) (lf 828752497295687716) (lf 118209782161559)) (node (lf 34638441930791) (lf 8265096193911231774748) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254343) (lf 1107970729880502284) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 1152998479547695112) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000343173) (lf 3162391) (lf 8707691942095406694412) (lf 10000343173)) (node (lf 12148121765) (lf 900827140072210486) (lf 140750642413636) (lf 12148121765)) (node (lf 499765) (lf 8265006130714777223212) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 16845832248) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888517) (lf 3162439) (lf 6789140491931134230550) (lf 24740957888517)) (node (lf 15772000427) (lf 8264843990133075312664) (lf 15772000427) (lf 15772000427)) (node (lf 13490495621) (lf 9371900851529957670964) (lf 13490495621) (lf 13490495621)) (node (lf 7986864231) (lf 1130537658029604902) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004497941) (lf 3441021) (lf 130854232637496) (lf 29139004497941)) (node (lf 106114751783085) (lf 86871887822876) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027366541) (lf 1130493675550572552) (lf 14027366541) (lf 14027366541)) (node (lf 7315529777) (lf 1130533262130511942) (lf 7315529777) (lf 7315529777))) (node (node (lf 31337759301653) (lf 864780749256523806) (lf 8707908128071660404772) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 7379481342685233922078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 137998239465486) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134904) (lf 127552476479496) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 135249460641806) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 12885426211) (lf 1153055658313941062) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 15973179502) (lf 942183) (lf 942183))) (node (node (lf 1417357) (lf 3211609) (lf 1153029266813255702) (lf 1417357)) (node (lf 97318390292621) (lf 7084324427007554584600) (lf 97318390292621) (lf 97318390292621)) (node (lf 963880284776317062) (lf 8265096208204882935862) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 1130533260654116912) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525703317) (lf 711652308504789016) (lf 130855172161606) (lf 117108525703317)) (node (lf 16308953267) (lf 6715398554930970476572) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1130533257969762312) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 1130537660848177232) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338640532) (lf 819749693805658147) (lf 140748629147686) (lf 101165338640532)) (node (lf 12416639157) (lf 9371765731446508404766) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 882790749048438804) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 7305739390291907379208) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 548883) (lf 3260675) (lf 1153035862943596552) (lf 548883)) (node (lf 990895282651873420) (lf 900827139535339566) (lf 1098975073886994480) (lf 990895282651873420)) (node (lf 516147) (lf 9371954882630858309662) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 792718756635082774) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1188989885655097350) (lf 3277107) (lf 108861583835156) (lf 1188989885655097350)) (node (lf 12416508041) (lf 1144024269602144328) (lf 12416508041) (lf 12416508041)) (node (lf 1441187619047702576) (lf 9371846805035894243374) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 1044925283906158628) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14026924173) (lf 3408231) (lf 129753378816036) (lf 14026924173)) (node (lf 25841409253391) (lf 7896026202248525037592) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 893029) (lf 1107986673805738040) (lf 893029) (lf 893029))) (node (node (lf 30238650327047) (lf 963853888912908312) (lf 134156257230956) (lf 30238650327047)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 882790748511567884) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 1130538761970434152) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 3195149) (lf 90169349013516) (lf 872488965)) (node (lf 319523) (lf 954862087988478004) (lf 1153052358839484472) (lf 319523)) (node (lf 2056371) (lf 8264952087519248678956) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130537656955863062) (lf 8523620447) (lf 8523620447))) (node (node (lf 1138699) (lf 3350935) (lf 96767089967126) (lf 1138699)) (node (lf 1044936279761125512) (lf 1144030862041055299) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1130512369261789222) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3309941) (lf 127555160834096) (lf 82814444134824463330082835)) (node (lf 7010555477762724118670) (lf 139648178307096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936859236700815496) (lf 138004682096667) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 1130537660042870852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488007) (lf 13087506460) (lf 1153022670682914852) (lf 100615985488007)) (node (lf 65424633258023) (lf 9371954881531346681884) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 10403037198) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001717) (lf 82472499068936) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 1153049057351761932) (lf 11074117765)) (node (lf 15369412773) (lf 13087719478) (lf 936857580050448454) (lf 15369412773)) (node (lf 12953559221) (lf 7896107278036934131756) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 13288128539) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1206988891270258692) (lf 3342663) (lf 6789194535126662774806) (lf 1206988891270258692)) (node (lf 8633859947400709554314) (lf 6641539518842936737816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509573) (lf 3359103) (lf 108864805060676) (lf 46731190509573)) (node (lf 12953460911) (lf 9371657643955939688476) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472298791108) (lf 828747552714588168) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1657385143260282928) (lf 1130537660177088582) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 48932092846103) (lf 10603749406) (lf 9076590809066900946982) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1071941932995690510) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089211) (lf 17180983304) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 747675609374965774) (lf 4765048839)) (node (lf 12282355879) (lf 954868679756480547) (lf 1153052360450097232) (lf 12282355879)) (node (lf 8523341871) (lf 7084369475098456277038) (lf 8523341871) (lf 8523341871)) (node (lf 548899) (lf 16846340214) (lf 548899) (lf 548899))) (node (node (lf 11611119757) (lf 3391835) (lf 936831191771381782) (lf 11611119757)) (node (lf 103915728511117) (lf 7895981166252251250712) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 9371954895824997842998) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1107982275759226928) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 810737553325326360) (lf 13959364688) (lf 99516339626117)) (node (lf 31339638579237) (lf 7822203199355556839452) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 127553751547992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 864785690951942188) (lf 828759094365454384) (lf 237595)) (node (lf 12416639129) (lf 7896071241543333707806) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 936833944576983060) (lf 778267) (lf 778267)) (node (lf 141304358887615) (lf 7674728314962298044424) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1098953083654438920) (lf 1204357)) (node (lf 10551816850382935736334) (lf 1008901984982138926) (lf 8781713125362212110384) (lf 10551816850382935736334)) (node (lf 11584834534455200006170) (lf 7379481350381815316524) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 1130511268676403222) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004103) (lf 3408183) (lf 129752305074196) (lf 13490004103)) (node (lf 11879620745) (lf 14362001475) (lf 11879620745) (lf 11879620745)) (node (lf 141300197744817) (lf 139649654702126) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 1130534359360454692) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879424137) (lf 3260777) (lf 96768163708966) (lf 11879424137)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745161) (lf 9371900862525073948744) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 1130512371275055172) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301523) (lf 1143997876692082712) (lf 135255903092846) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 7896107269240841109532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 85221547114508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 140754334613612) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 135249326424076) (lf 1409392645)) (node (lf 1368227) (lf 1008905279020367907) (lf 1153030369411907652) (lf 1368227)) (node (lf 9224227824150015983770) (lf 7822239236948668891180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 11007123492) (lf 8523603999) (lf 8523603999))) (node (node (lf 5033287691) (lf 3506497) (lf 114359276273686) (lf 5033287691)) (node (lf 3154485291) (lf 5829873772398985314328) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 109963242962996) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 137999850078246) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 3277175) (lf 135251742343216) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 8265105198911463276568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 698136016694919176) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 140754334285892) (lf 7449976937) (lf 7449976937))) (node (node (lf 6715326495144419672198) (lf 1144003926019784732) (lf 8560181053094384680996) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 7084324430306089467934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 1130494775464869902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001657) (lf 675614716802023432) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 6789077437138304417806) (lf 13221798021)) (node (lf 125905692565637) (lf 963870381587324982) (lf 1062958370959065158) (lf 125905692565637)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 720923) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049483) (lf 3375445) (lf 9076590800270807924758) (lf 95118293049483)) (node (lf 26941055082509) (lf 86871619387416) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664485213765386246) (lf 109963377180726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 891809493645049904) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657363) (lf 3473791) (lf 130855037943876) (lf 86321931657363)) (node (lf 1581233) (lf 7084324429206577840156) (lf 1581233) (lf 1581233)) (node (lf 1062970471896088716) (lf 891797947497889800) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 114359611883600) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846089) (lf 963857187447791646) (lf 1153029267886997542) (lf 48932092846089)) (node (lf 31339772813337) (lf 98966650126366) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 140747891392526) (lf 48934106505241) (lf 48934106505241)) (node (lf 208914994659388) (lf 1153012773199069192) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 9076626824669780443150) (lf 10134610055)) (node (lf 15503646887) (lf 1144019866924638272) (lf 1099008059235991640) (lf 15503646887)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 140747555405846) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 7379481339386699038744) (lf 130304812884109) (lf 130304812884109)) (node (lf 40136939708425) (lf 9371846814931498893376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908937) (lf 882806692436803640) (lf 1908937) (lf 1908937))) (node (node (lf 6641530511650192507012) (lf 864774695634100248) (lf 135253889826896) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 7084360458003596869660) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 140754333794312) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 138004682096728) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302683) (lf 954857684640227372) (lf 7674728336952530599984) (lf 1302683)) (node (lf 106115288703129) (lf 7822320294045380313118) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 8781532959386884407304) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8781713103371979554824) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 864790095440904244) (lf 1153029269094957112) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 8264925065921484406828) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 85222218203158) (lf 15101305045) (lf 15101305045))) (node (node (lf 1122437) (lf 3178809) (lf 17181081620) (lf 1122437)) (node (lf 15637717129) (lf 15033983072) (lf 15637717129) (lf 15637717129)) (node (lf 9445602264933595545776) (lf 8265105211006091182126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 140748495478820) (lf 7315693605) (lf 7315693605))) (node (node (lf 96766553849992) (lf 3375473) (lf 129753513033766) (lf 96766553849992)) (node (lf 97318524510375) (lf 9371810764144247308312) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 139652204838996) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735143) (lf 138001863344196) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985504407) (lf 783715955829489692) (lf 747687704002871332) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1130533258238197772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 140754334629998) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 1153011673955860492) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 864791194952532022) (lf 1044942872669519940) (lf 10773132750418740527108)) (node (lf 4362575901) (lf 7379562415175108132908) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 11811553307) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3195205) (lf 130851950936086) (lf 13624270987)) (node (lf 7181033515) (lf 7379400274593406222360) (lf 7181033515) (lf 7181033515)) (node (lf 11953940559313576148996) (lf 117659824472116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1130533259983028262) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496403) (lf 3219847) (lf 114361557975096) (lf 15944596496403)) (node (lf 3288719405) (lf 6420178592157042720796) (lf 3288719405) (lf 3288719405)) (node (lf 14027415749) (lf 1130485978969063432) (lf 14027415749) (lf 14027415749)) (node (lf 7449944113) (lf 138001997561926) (lf 7449944113) (lf 7449944113))) (node (node (lf 7896026205551489900678) (lf 810737553727979550) (lf 1071946878650351652) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130511268139532302) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 107761266884616) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 91268994875406) (lf 1543577607)) (node (lf 30239724199943) (lf 1144014371850010678) (lf 1153049061244076102) (lf 30239724199943)) (node (lf 4362592311) (lf 9371900847131911159852) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 16846225512) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11610988677) (lf 3408215) (lf 828744800714293270) (lf 11610988677)) (node (lf 90673421238059478307651620) (lf 9371657641756916432920) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023060679) (lf 116560447045686) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 138000521166896) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670547) (lf 1335363) (lf 114362497499206) (lf 117108525670547)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 85221278679048) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 1062963871671484496) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 783720896249823267) (lf 1062940778773020710) (lf 101715094462613)) (node (lf 1405158271937331224) (lf 9371756724247253647390) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287234073) (lf 747682760227078164) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640414) (lf 7674638242969750470664) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 140747018534926) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 13423370312) (lf 140753863868504) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 105564793733166) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 828752501791981604) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3514795) (lf 1153052356557783062) (lf 10671480967)) (node (lf 8707709976289488486540) (lf 8264925054926368129048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745223) (lf 139650862661696) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 1130517868027969592) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 900803493190197272) (lf 15972810840) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 7084369465202851627036) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 698140415009931276) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 17181925464) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 1008900885470511148) (lf 891809489148756016) (lf 10478020865789331144716)) (node (lf 12416622745) (lf 117658348077086) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 1098963531162615828) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 891787498916200456) (lf 141304358772929) (lf 141304358772929)))))))
set_option maxRecDepth 524288 in
private def p38868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d42725419845e04ac0e383a904d6065443c8849923a2122a0bc07b09d10e861268175073b0e8420d839ca82b07c431784710fc64a7c10d54138c3e504631c8658a81f068432085c4a81b059c3138598a12711042258c24837f06fc84581d3228106fe0e881d7212506ee0df801f0375502e231863126f15026a0490932282071c85c5409a812422c0e79082a81307540e490b0a80f04c40bb54058c3e1962a01c02501b24af2492c949110f249444354018d861bb29ffc6b904b54ff62c6860ea7f711ec1e353f98d1a00aa9fbc13103714fd63e78730a55f4abc18d491b915e246a9f9c6b125f94fc6362806f27df1bb49f6c913127a231c26c4243845a00e416e8242a7d704c40be53a3882e4e8c4a052d383ee4b4c30753df82be4f7a9f4c23704ff1b9413f53e7900219729bac47526e9197e20184a48cbb197c2f9865ca7cb256c456c417117622b29f1c3b927c3255444cc93b11314f7e3138492841f07d410753dd880612729edc7ef08ea1cb29ecc63d0cb14f5e2b58762925324fc49453d58fd21caa9e9c239058a00aa9dac06327694f461d5826aa79f11d424e53cd860a1cba9e5c0210d1d4f2636884d9895a13629e3c4ad00de136a9e2c86d125b247449653c380aa05e29e0c2370dc21a3a9dfc26b277b1ccc41247ed8fda1cc29ddc08b10d321a49dcc93f104d4ede3998912a76b12b426c93b381164ec6463893d10494ebe161832ea75b3c341bb8e00a757160c9d4c94711b724ec46d53a78096133a3afc68f0fa21d7c30753a5882e22c49d1c9511149250e230848a9037250c40d93a191f619329cfc43f09194e7622087d4897f12ac25f539b895a13529ccc93d118d4e5e2fd860d0aa14e5600480caa72708b41215391865e1cba9c7c4470fa94e263e89388a71b12ac34b8507097d4e2e418886aa7131d6c307538786ee1a6401e8244a70b1a5c28586eca7070f74439893d113d4e0609881788fef190c24287f6a56b11f495a5379a6f219329bfc625098a15429bec1f108d2061410d535988c24d629bdc64f26f3123c9bbc8fd11fe22da112c1f704494dc631d9370a6eb0b0c1a38334a6e7184c2ec8648a6e31f3c3ff84790fed129e40e885e830307bc326857f040505ee0bd80170301129625384190949202e41388098022202c40444ed80fe13b29b7c7cf0f261fd42fe8762a6db193c9b5c7e526d34a7447c5367868e4b92427c93b109d13b625a85bf0dc613b29b2c4830ff1211634c824290270fcc3e5458f902621122c5c58b0b1e183a99fc00b00024cfa9b1c6250aa94d863bc87c8a6bf12d429086d909d54d761af83c8a6b701540be53598882123a9abd34711414d5601281b8a6a724f44895351826206f23fcc7cf0ff1228e48e88a2a69f12cc11a805700554d362b4860ea69714749a15349a6921bb2420c93f108137466e88dcf0c1d4d269a38914918723dc4615347927e21a29a2c52126871b6499d5341826610da438c053072a05f240bc81710e103060fd80c0a67f1a5c3769301098123a648e88e8a67b12d4273533b896a13a299cc6df0dce0cc2996c4b526590e1e1c386b70eba1df2992c63118ad216e992885aa66f1c6c19a533591f2193a999c025036d4cc637e872aa65f1f3c13f86e10dca1fe2996c6e709d14cae11b827ea65304c40db53278abe1962992c95111f14c8e0b8815f00554c860ad816b00550836313820ca63f18942cb531d82c600aa98dc4b509d9238e471864ea63312d437384eca61f07d49875317846e1b9c13f531588a6128a418c93510614c360fa930c908724744215313927e22fa46ec95111b94c4642988fa910b251444248e3a54a23ea470c8ff11c5207640e88e09137238c47f889aa61f18a4986c453041d4c2e46188f710dd4c2622892daa60f1bdc29a53058c524a2a981c6ed260322fc49f8914a5ff4bbc97ec6fd0e314bee1a592e28e9f253c3a752f9912624ec4a352f78dba1caa97ac2c306614bce161871704960bea978c67f0d0a1caa977c6730cea1caa976c82112954bae061870925b5253e4a78951123d4ba60ba84cd0b3d248e965871112921d3c40fc81f12454b2e22492caa5cf4a744a052e588a21272971c40109394b861fb9294a5bf03ac10752dd847208ec21b52db85860bfa96cd2c109194b5e4598853928a214a43fd2c10915201e403887f05814b56123845505f1089e0838226a5a704e41124891928a2242968c4b70972183a967c5670b694b3609e87650b314b2e30e92c98e221f62963c35f258b0b0c22a8436a58707bc30e8202a5834a9445952bf88ae059424952bd841e082c22b817ca5770fbc0f552b98c3a1f5a95bc16d03d94ad60fb819f04494ace35a84cea563219c399c93d10e51cc6398867d0e6522e64ad848b1047208c45c4903900e240c33852af8fca255c446c9251119222e4a8888aa55b04c401552ab83ee089a954c5690b314a9e3a787d912424a964a28942a54722c4950c95110b54a7e4ac886391fe218a94ec951129d4a6e06182fea533127420d83c8a52f0fd494ac44f09394a4e22b8398a523115417d528f891e4a364a7895111614a2e0fa80ef08b2083a410c82110ad08360fa81670419124e0fa820c8923124c2048490a51307bc30b843f04054a1e0f8863108c6086a329c0ad03d9194632985e70ca14a161ec845f0921) (ReplayFast.packedGroup 6 0x3442880c073128b4cf44a2505da0ba441c8809103257b01a495e48cf919e4f228e3c7490e8e471aa10c47b0791507688584f9220d4e0e068802aa65f254c979d2a525954ba609893f7037a11f496fc63d255546ee40084a4a36b1b549984945928a46d427d91baa57b4f243688309119f233c43e8268a36f210c00849518f7612924a2c51109f246da275c6e709d524fe36c84ea8303185c0c0493d80c25072414c503105124ee0fa92bc926f1b14a56493580c24e0a48ec06f28e9244611b932e921f13fca49490d80ba5262485c3ab28f5242603094468ccb01ac33249078966509a47fc06f28c523f6256942091ef01bca3f4845845a211247ac62525d1080e0f78202842f07c410b421d83e20872479c62925bd09061168240847f08b411f4245845a0912102c1ef0409081e0f7820683ff07bc0ff420183de080225ec4ab0979130e25584c2843f07c410f421b83e2086a10cc1f1043109b6117826c84cb08bc13244db895a136a134c22f04d1099e1178266844f120411348f1868a4bca26ec4ad09b922ee28594b4913b22ec44e48659176219242cc8bb10b1223e47f888e825f23fc09748af91fe23f240ac8af102920ee457883a906b22bc41a482b915e20aa408c8f71021233647b88cc906723dc41948ed927623b2449c93b112522064a28880901f251440748a792a2229a44ac95111290d7648e835c91df247449b483d926a20f2160c935058120be49f882e900b24f440246d3921e1b4a476c9110da519c6486867091ab242c33848d3921219c2455c9070ce117c647a85f0915323c42f848a791da17c2447c8f30be1220647785f08a73235429c483d91a614e220bc8ab082d20664548416901f229c20b435d911e0d72160c881058104be41e812e808720640214011901e0042406c80d002120164028010902320440084815902a0042342c6850e3151ce0fa9472a8c301a4a3054c18c464f62a24c06f289151662809458a82f12d4a0b53ff846a4ffa9ebc7d127ad090e34f8242a79301bc9e4536788ea4d9a09dc1f902751d8e3e88762859f08e416747f38f9e1fca3fac7cf0fe908260fa8208841707d4105421183ea084212dc23504b51c1e3e9870689d712d4275436b84760daa2bac4b90ae9088e0fb8222845307dc114422183ee088295cc44d2571522e371948a8fef1f3c3fb531781024c5aa18c42b084a0f2226ac6c3095a50c426a54bf832e00aaa5ec0fb0055515e2859456a9771a5c135c6c5045e4edc135543d871210da181c13128790bf617e841d060552e628f933aa84b142ca1244e7896a168427354b7816203e2a5ac03f284952ce03a93538dbe4cea439c6c310e64d4ca0052c788f64b1a42bc857082e23fc45548c786da05f243ec8af10f921ce11784ad10e6231c13584db074616840de54b18a7a1552a57c63f26c9515e01f9385260250929b6c62f26d9212ea2b884aa95b02449dbd3b70dd952ae34b86c327dd500e314940291b3251446c542589561a5ca1254a980c21bb448d949ea9374b5c24453fd895a526a98cc081263104d609a860e8b2316449fe54a78b52343a260c4ab09815296117826aa8db08bc362946ca9471b0c26c54a18d8650d213fc07d046e0f1413f549f8062074c046549d8dd60acaa4dc5a909b550b6117942ca9331b14a2354978176183aa4ac07b2635524e34a9400a7ab1bf49ea491b923620aaa48c7910119523e9de8086a91b1b64277933aa91712d403f85bf09d550660359418a91318942cc54878db213a625a807509d151ee03086cf28f54e0e1d59383012120de49e8836914b25444528416a90b1bd43475447845e511aa3ac5a928e9520e457884a89af20ac45788cf095a135aa40c6850e5d51d625686d128ea51fe1d49448a8fb12d436c852509d151ee04887550f1e515c43e459f8f460f322cdc59b0bea167aa35c06f28d551e622882f8a8ef1e8c2e344cf8966133aa3ad43b09b5232607c8839119151ce313820a8ceb19d439754718c0a17fc2e04847927a211aa37c3ad0f1d1996332866128db0ea4135546ba88650ec048546980c65146a28808c85ef0bdc38c4091845e0242a33c38f02f5519634086830055518e25683b528425124a1dd43b1199518636484d8a8bf069c0f5545d8e56516e3c9868ea8b3018ca215457915e24e2482c93f120a19c2a2ac927126324f44984005800a06529e8c22f00c2024636793d0811f023c0008090a8a712ac01a84c0a8a320ac45788cf2791513e37e872ea6a3077c9a8544d8daa1cba9dcc85310b922fe16584368f234ee445f478d8f22199c3c6544b806a4e9aa24c22f0da209aa9dfc22f03960ea49df808ea88f0c241345445860a0422a21c4ad0d9a169c26d5441890a50fe321822485df246437642e785de0b9c21b543d871e05f2a1dc8f710f550e62ff854ea86f1a4c3765435905622bc46784d8a8671b743d686850e6950c6376942fa732244aa16c30b04d14e9e25586a10af613022e4c4b50a3e4e9a2e3c5c70bfa1722a15c081265950a62b485c4a84f1d6435a868ea84b15f426052b389664acaa11c05f032a0014046541b876a506aa10c6cd0b5e136a414d40100c6246404683cf91ee20a21e6c3cd08460f3a9c3c22d270d506e117941a907324d441c541f802e004c0db541d845e09a49de808ca8371b14035826a89cb)) (q (ReplayFast.packedGroup 6 0x113c7e9563184de0cc2b17c41d0832106c13783310fd20f22444c4530941081e4448821040d58b6072930eac570d2c25152818e624a02970c34f25c158a631d87fb0cb5589e3b692f8ac4b096cb11c6b70f914c76053840703d6047c0f6813100ee03f498e5621814e587e1fd81ecac3b236c2c348d584f64fea408c81111a9586e04e8128ac331d9495c561788ca1f8aa7bc47329ed46ee20291ba91c3111c3b687d68b6b23842da5615848e0d841cb561380fe07aab08c5630c421962b04c0df2c11583e161834909060cd2b06c247072d582e39187e4ac13034c015560786a6091c15456058bfe1552b01c53d0aaa58062a895ff8d62133aafec88f129557ee96087d8abf31664afbc6050aa957d69f087e2abe7039c09455f182da166297cc44725f21f5a44cc89910bd564e22c9592abdf18ec32c55ed8ada04eaaf5c101065d564e3119592abd3100404c81eaabcf113430e95e58e121f62af1c247073157862b485c2abbf1d941cd55dda15a1552aedc13d073957660b6839a8e9f1c8c3a755d7880a1292aeac94b115e1922ae9c4790ffa128aae8c07f26511d3e3a787e4a9c31b74a7055cf88e60fb424e55cd8c7a4ad2ae5c7112596572649282de862f223418b55b38f0e0d6cad955c788e60fb4250559f8902567aae2c4710fc6570e94f821cab831b8c27255bf828e080a97cd2f9070556f621582faab771274adcc42505f556de0b98492ab6b223c4ac55b3a7ca1f9aad8c34f2b5f11d419a55ad8f0e1f8aad5c8012b3956a61b988a4ab4f17f42ca55a586b62292ad1c6390cb556860a88206ab3f040c96f559d8c3e196aacdc4012b330d5c252559786ae200432f484d82060cd20ecc84d03b123864708958ab2b1b8c274559381c6083a426c85310994a5623983e1252956461f691baab1f060c3bf83caab1b09bc197558b8c464c32ac4c623041d433603f933c9fa711cc1f584a09f6343347e9806f00da3ec27e9d0cd1fa601ac7d950cd80be018403190cca763018428086d1011a4ec426d55878d4a5492ac2c1dd27ed46b629291acab0754dc1bc9356ab030174043557f83a2548cabec869011d55ee020953726164e9a956c077255955e63688268aaef4eeca925575879e023aa7dc07929f555ce34c8033104e20949a38733108a0914a138443056e2062ab8c0332776554aab7c641044955b6a7d832d03660422ab5c1d7011d20663628061284e52941ad84670636223440c556980f64d4aa48c03503ae52449d354258062527c3c89424aacf013c09454ad8b0252b2ab2c0351051558e36286ecaac31b149c2555f8b421392aaec0b104ca202607b818b10115206452888305c519fe33f9480847f0ddc11f55478d72551aaadc6a306fe021caacc8690489231e35288c6aaaf190495555558eba0daa2d8c8df0b6116ee2dd931aaaa71a64a9242cf8e0a0b3aaa8c0350119553e2819400aa9b00bcaa5c05d01155526098838b02f9551e02b84ce85df0f3c1775545838a0232aa1c6a50af951ee02a947aaa831a8ca92542d8d9650b2a9fc2d7019554f6040934aaa771b2c484553786f254daa9cc07f268554a636c9528aa5b1b2c017952caa6f1a8c12255358d4a12faa99c02f27691c1e29d8706aa630d7c1e55357a6ae0f72a97c6cb00c254b618a952b81164ef413455298a42505aa93c805105a032aa92c03905ae4e4aa91c03f06ee0912a90c06b075252929f7c06f0d8a1a5c27a93eeaa27010427a95130489547ea828914aa3b0d7c23d83caaa3717cc2e2551988aa4b6aa8bc0e70aa554560cd813aaa274d1c48a9400aa2317f432c481780821a942be8377118a205c122457d8afa1302a86c50b2a19543e97387e4aa1b1a949c9930b0981542e228849d2a13109417f47e1a7ca1f82a83c6c526934e1c34c9348aa0b4d1c12254bb875252eaa81c1652a03115ca7fc6290925231e02084c1048a15dc46354fd901e225c1dc455980c2527a2a9c5530bee1562467c6d100de0c2c46754fb865a1b8499554bd826252f49fb54f98d864fb2465c8cb27354ff603693fca9ef0fac24e54f588e6127aa79c64d110223ea464c06928c20c3446454f186be0e5aa77c36727ad53b6165868ea9d71ed432e54e988ee128aa73c59502f9539641b80f6a9c711fc21b48cb91d2232a2f1d4430b4e178aa70d2f10f59537e4299288a9bb1074107546d80d651b2a6dc8a710a1536636f931aa9af0fc40dd54d5a7324f22a69c48529a3190c95554cf8d2e1bb2a66c3a304d5532e4899400a9931bf44834839815620e2a63d313122a4e12a62c1610275530e34a86eca96b00ec9c654ad8d421302a53c41907a1203640680f8a933114c249494588ee08822f1c8cb11d2178a41cd47510722512974c3a925d150761b0813a907351d4a0e9108901b20e4406547f8b2e18142a850ad8bfe19624a2c945215a441ca53910aa8f7164c959547580ea4cf28d6c075127d46a63218228a34714f406051019d0e3a2430750c7a18e0ed48d650c987520eac864505d8bfe15424a2d101128a0a9c8824945a21244044a2807328ea417414791a90e92468a82ed33d20b951d61509104928b01cc4a29108a8c74a8410d543b80ce5262a13c6c504d14ba69e4943b28914406884910100e64cf4a0e82a505264172880d10100e6442c0538d0f164207542ea908725d2) (q (ReplayFast.packedGroup 6 0x39047168f098e7e35a2716c1fb03f24d3c720850f0e7e3ca2004c0091cb137ae02e8dc49bbf1cfc7a44d7f8e7e39026bdd32d055935c601788c98d864ed245dc0b111910e3e3fa872a801339040fc81fb071e002469a8d53269e3514aa9873f268e35a448a81fb03f24d3c6a2869928021d246ab88bb1ab500267258e411aca07e40fa81fb269e00246c18699006635c448a8919268e0f3c122808f06da070c0e681d31afe35ec6e9c055280d35c60fd81f9269e360c34c873f28021d246d08d911b2a22ee28d9352801300240fd81f9269e1d242a29108801300bc16b95532ae221ac004883101950e3e720838f1ac90efe03184da871f0e3c41383cf26262464b509384871f55ac6b88697071e4c4c48a873f270a4fe4a0086bd0d8a22ec6e98d911e923d44756954d077e53ec6e04dd38c0618240fd931b1bbe3b242e28f9b1b4e55b4aa68dd29bbf13b46ef93d528ca38a26efd4651c6522ee7848f0f27aa3c4a1c7c0350d2e12ec45d84c1274e15dc722808f0116070c1c7806103ea3b14a338dde871f022c031808f039a070c0fc81fb046e0a0c1c78deb00b25a921c7c1f503ee58dc0bd838f1c595a9e0fc81f500a605e2ab5cd711a6a353cab586c51a920a0c6a2955310de230cb50556b80761a5c0fc81f50dda515c48a8d3b26264d1c26093a72b0e15dc6b68d45071e014c0bf4d718d2e07e40fa8d710dda515c48a891926264d1c1e7956b1a6a34ec01d958709824e9c6a285771ada014cb51c39502fd35c635e86bf0d825a9c41396a32ad635c2b53d3132d415a9625a802aad4755ac6b456a18d821afc35e86972d4235a46b8cd7127aa35d2b50c035097d5a7e37e93c0aafb08d411b82aaa8cb073404753f98d821bb2129c25305f11a2e0fc81fb0d164fe2a22c0631e9b075c0464f4583f207eca324dcb8f26372c3b144dd90f6233426e4efb90d2021a6ddd57d048535967208e631aca18342fd8dbb0096155a772c0b1019536ee6dd8d409be7394427a8e5c9b7736046dd87451cb936ee30685fb0aaa3d1434f952510de0f3c7728d65005a07ec0fb93451b7655dcaa6806300c23704a228eac9b7736ec34f952510de0f3c0168efb00c613dc28080871e3a01546f98f7d03a21f047804efb883e0b6c21882ff1e9a08f420f85fb085a182479e850d1e2a01541cf8deb0b320dfc2bf8c2a9b771a7ca92886f079e21ac41882db005a032c00480b12aee021c27787bb0f7e3df428081d71df655a46dd4f819f023ce42898f3c9f0313f42808f569e6b1eec79a4f458c1a07e42fd81fb1f023d14b4f4dff8eda05446ff569f810a0aa43e08e9e8f2312fc3c8808a9f033b941438f812a5707ec0fb9445865a04227c0d44505b635940168db101623e04413882f01953e060168f812b01511614382911cfd3e4e318840a9f03075c7454f5f80c250b2772c73b1ccd39ee73d830d06123b0273dc60d0c0617ec3048db5061637426cec1fb03ee04226b2c41f08620bfc30681f90bf607ec6b28ee51b163d7c73d82dd1b3a155a7afc60d03f217ec0fd8f449d233aa41848dbc9acb359430681f90bf607ec74882d905b6360c7a2d34f0aad3c960fd81f702120c14a954ebda77a022a748c41f08620bfc4fa4df988c612324fac1f903f627cc4fa802a9b3b12cc4f9802a9acb107c21882ff03f207ec6ce8d65005608d474882d713e5372e3dd87f49acb107c21882ff2d3e3af46ce81fb03ee12cc25a8f251e8a00ec368806f1aca3a4416b86a52726372c4334d659d7a12d47a2806f0da212cc792803b0cf207ec0fb825b1bf23e0414f8d6509ee022c4128dcb8e66511c13494451b9537e675e84b51e8a01bc36884b31e4a13d46fc8f5f119a13627afc87b28761d246e581131ebd37e62598f25096a3d1427a86eb1d7a01bc01d8d6505620e2c1c6808b1bf23e4c413931329595a7e30681f90bf607ec11b802b0966155ab4ecda10e7e362ab4dc26f07de0ac2b4cc16d07f607a2b4bc4b9096a170ab4ac6410f4606cc2e256938fa61c0c30756918c4e02fc05c860f0842083ab47c6172b7d5a360d581b100555a2e31781ef0c2e2202b44c3952cd95a1e25984b70a9d5a1623e864103660892b41c5350a5e1b6498d568188fa067c110567f8c820684111567d8c820684112567b88fa06bc110567981d60842b3bc6050bfe1712205c21d05cb216c32642e185ca102c170567584ea0f32b39c0f102494ea630c876d0fb64ea42c35671812a59be1a681268b0f159c2e88586a42f0cfc3919216acc310f419e9660abd7107420c82712bd559b635b825aacd709c4154566987de09d4154566789060cde3cd863f0fe90cce19b8425066559960b39472ac77115cb1d5663814e0acab30c2b705c5597e13783ccabfb57f43ec56458f565912b2ec26f2cb750c41985659834a07aab2bc6ad04b5595631192beaca74a343f1565181ca082ab27c475066159362b8813aa5f711d497d564b8c4258a2444c405111158ae23a962aac93113c1fb84a0ac3b58744a356478e46590ab22c1a70795590e23886370fc959061ad83b6ac7f18ec32d563d88ea0d3c24e563b82ca08228ddc3572375577e09e95dea5c311d4970563988e61272a40c2b7290158de1de807d26511d3e19f874ea7c34f843f3533781e24cdab1ac8a511060b7ab19c3f90941566620195989fa7) (ReplayFast.packedGroup 6 0x214156827900fa016c6c18e631b16395404588252732209c9a380211dc23a3c6cd8dc91c46561cabb88bb11fa3c843518f851f1a53247c44e559b9e3d04707c5150a1e3ce42a28f149b9f140c2808f6e9b6336c4a308e949b731b2ca168269062a36e26c5c427001201ec2188081065e016c7318e0f1e1215146e78ee91da63a8c6dc8ee11b16143ca964dcf9caa46dc6e7873f1b9146de77788250e663d6c486953b1f093d6e75c873f1d813c2637e86df0e5d395673185451e1238b6790850d1edd383e0048e0f1caa38b47ad85131edd395603d807f0102016c72a8d9b1c46372475c9397236d395602d808100fe01ec3a48e1d9b8638746ca8eb11dde00bc05883091ca93bbeaa68d809c1f109c004807b08620204197807f1cc63a8c6dc8ee11b16383c76d802f0a2a54bcaa68ee9104a1bf436f873328363bbc39687e91de9238e47187d89a7734ec751546787ce0ffc0dd54658dc20c8ca27545d82160444004544d83f207ec343868900554eee2ae8c88a7671b74397538b860a4e2a9d4c5932d454e2e3998268a36f00bcaa680b11cab39544124f9b8612072c1d49581277a0992789c1f903f608dc040802a9df74eec9c94e9180c2022a72ac22f106e1ccc134826501ee19a40c588049c8b18dc10e4df3802604226d7c0790211359676d8f63285a3ac26afc61d089a1f6269bd2a3091929964598488916b221c45a4a29829232424fad1b702a926063cd85c0923b140448e468b839a16a49d84009801202ac6b2800913ea1514218841f084e34dc17c824b0492091c38a8235053e0a6c7a2868b0d1e12d424e8d5f1452299472280a707b6260269bcd65001227d472081f903f637cc11a86b300920a1414f825b005612d42a28431084e044c6d7832f252e357c71d83091a6d37ce6b289f50a8a392c720800913ea360401d8e3705ae561c43588311dca37ca1c7c041071d37ce0898dae9abf37cc72549f58c1a17ec00489f5046e3e6c2a84c1182964ea24face551822395472080091abe107c21882f91df627d473980ab2ad139ce30686030bf618246c882d7220127d604f89f49cab3bec2188d5f1caa00247208d65084e0cbc7898e731cf64cb49c5803905ae4e5caa9886b10de20c446193b3296a3a429d9cee51b82012c7a294b8a72f37241848eb8a71739dc1848db0a65b1bf4a264e739c823c4c2138431065e3bec20f8d5f05f20024739868313c20b5c74394b9272d39ce77d800903f207ec739932c9f3707e40fd84b3009600aa789cefb0012364404f8f4501564cea77dc0091c8210c40fc842703f63bec789832f1f36361c6bc830914224cb604f802a9f3710c4789860d1df6107c6af82f91caa002472085fb0aa2109c218832f1f3607e40fd804b005602ac53d4f9b83f207ec2788f9b00963d1401586890e5e39ec5084f9b9d0636f475482d706123062789cefb083e10c46af82f91caa0024720860d0bf636046088f130aa207e40fd804b00563e6c05589f105ae38da7cdc4fb09f23dba789cd650dfa107c2188d5f05f237fa608c431084e304277dc60d0bf612cc2a84e73896a394211fcefb047d3676218841f1ada0a1c17c4d8f8da24ed26b6c6a725f935a60458827262635a2004c0090251357e30681f90bf607ec6af4d699aae12fa6afd34f0aa1355e33093b49aa7354c78e85091ead354e28685131e31353e77b81d71e39352604593bd28593516030948f28590e3eac3930b2a690026004838f1cb934ee6c38ec11d5a22ec6da438f871e047a608c3311b391be601780351b1d0e3e20f84310df20be41c781fb0862109c0fb8109050e0cc237cc38f1aca151437c8431084e34ec1988335050e360c73987b5182134ee6ce811e9a6f305c1a18c7c9a6b1b249da4c11aa52356c7368e511abe396237cce41071e35943538d350e321be40fd81f90d121a1c0158c110f7635d2634d38b019530466a98d690862109c6348d3b1a6e0cd41868c109a7754a46ab86c9050e35b4350803b09563514116952510ce21bc48188c30ece130a608cd6d083e10b414382911a8a353c1cc82d706f23042634cd531ada1a846b48431083e109c2fd842d0c123524198830b1b3a34dc0338f1300a60a7469d859d073631a46a74f139a923514a928f0fa56250b2634c58106f631a26efc3e707350e3e6b286fd071e37fc6ef4d83806600bc6c14dff8d4e1c626efc0091cb935ee0299688871f00241c78e5c9abf018c9d99458871f1b546b286fd083e10c417c8d5f0c06109c6bd838f0c121b540fd81f9083e10c417c934f1aca1acc11a86fd0bf610b43dd85950ec61a3c00d87bb08624b546ef4d7b8daa359437e841f08620be43598d5f03f607e49a782350bf610b430481f70f721ec42ca8d7b0056377c1cd96a70e5607ac3cd879d0381377e0fc81f502fe1bdc5428a291bfe26a26bdc6d5046a006ca2e4d5f83f607e49a784ef26a6356c6ab8d5309e6357a6adcd5b09ee143479e4d5b9e2a140478e40099aca00246bd8d5b0a8a13bc9a98ddf1e13145c2878f1c9bbf355c27a8d529ab735ec00484ef1c8207e40fd8ddf269e3c2469a8d451ab60b5c01c955309f621ac6ab88312ad23b9469b4f09801238b628b85151ead377e6ef850f0a2a3c626efcd5b0a0e354a6bdc00909de39047168f090a06377c3758d7a9e133c247204e2d8012)))) (q (q (ReplayFast.packedGroup 6 0x4e4a00dce63085a006c6ad85451f01006e0428521001201ec09184b500363c4c731842d0a8a020c754850d1d69020e0418e41085a12d400d8f130a42002403f807b1cc6109c218832f1a76151437c86d909de183402d86030c121b243dc85c509c91b26364850d1e52353c6a246c99c3e3e6c780460d9b7a14346e24521885a398c2a68d811aa510b6720801b1cc6020c21881f9084e07ec3c986f90d9212d478985212a520cbc7848e7b141600ac02d807f0a92109c218832f1cf62824506842d0116209c4128733106e18346dc8d871b6a382c76688090f820f1c638460d8c1a180c2fd86091b423b046e8955d1c511e4e3c986c98d9239423c9c7930036398c25a8f130a9a35244648d571c9612d478981fb03f200ac11a8909006a022c41393131e4a198425f4d5780c238ea464c4b500363c4c464806100ba36d2464c427096a006c7898431065e39040fd81f91a9200ac11a944d0f26020c731854d0db21cbc4644d498f26020c731854d096a006c7898e410862109c02d807f00f60cbc69d8e7b11920a746ab80350116209c41293130e6612fc6a486610f7609a47664d579c2a3aa47948ef70d964efa6a4c035097e198435082691d8934ee36c944e919323243a08f191aca00d475e48c99d2a232479449099cee3aa4464c0331ae11e4e3648e41003600243c9805b00463ce4789807f00f638723c9c009010a1e4c03d81228f2700243648e410106398c48487411e911b2672080831cc6018c364802f0df21e4c6c18d95053a365c6c681d7011e20949cc94431b4e1b5c3a08da127aa36a23c9ce631af21b2237cc5450a921be2364ce630f26152469d879300c6006c04188c9050e35240458825273236c4031808b104e4c4c73193b50d921534a9a8f289a9308dc268808503f207ec03c802b096614bc53f4d3b8f26398c04186a70dfa1c642a682d105ea34ec0318d691d0534ee031808b104e4d1c6ab9392921b008c9e547938012398c041890d1a7601dc03c80210d4e1b5401186fd0d1e018c045882527321ccc397872b060a55e470588fd0f263b2269dc6d50dfa10c42138d9d272120260588808921b018c045882527321ccc72080831a7624349da86610d923684abb82871b6134ee0048079119124362688d3b1cf655e2464cd8f1191242601080230d4e1bf436a868f0e56180c213842d0c12372a3acc4bf26164e4a00dce411cc6006c4848759005a394469a8e668eb3004c00480510a921d62484c083002600244848e62919334d476047598eb213dc2848f388eb33c5427e8f188037004c0048083010a232412e8d490db2013c0268051005a0064009801b1cc61a9c48687589ae3022c41393132a6924360288d5300c200b40458827104a4c4c399942d097e013c73186a51d2a242635386fd01da1c623accd5300c2398c6f38e831e3a2434a4f8d452ab620947948f2d0e661bf434787591e621b3c4848f251b79232604180130012013c4648e3b00a200b46b882911b22074c047882726264d1c6cd8ef72a8639fa6cdc01300120144027802d1b363a0ca568e990f763a7a6cdcd7f2a6e3cd47964d919e3a3a2c7808d8b8d4a55fa6bfc6a52a4535c60098009009a376a6a4c0130012013c0fc86030c1207dc9af82a9080e1ee41f881b70b8924360e98f1c9193004ca4680839cc6020c464890d0a2a143c6b8490d9192020c731854d1c59232672e80831cc6352446480351ae123266a488c90106398c6bf8d8b00b601ec2a48edb121a3ac26c5cd7f1a9223240418e631b16366c75880611b21366e21884271e12043c1974d918d8a3642486cdc31d7a24326c8ce630862109c7848f25065d362e6bf8d490106362c6c08eda9b17364473d8d8b00ba022c4128733284e3d6a6c8c0f11b171cfc6c54d818a92398a6bfc083119212d4789804d1a92398c6bf85491bdd35fe46480831a92398c6bf8827262636026bfc0810116023c02e81d31bd654ac6bf8d8b8c1a180c2fd86091ba2043c7b14d498e923902464c0831cc635244648d79806a153472548c98e9223246bc4d81917635c26bcce630a923ce26a4ce631dae018c6a4808b104e4c4c2a4854d1db64e347694d718a92153478c4d49806a153476940838012020c03c8d711a923d6c7514d498012020c03c8d711cc6362c72a8d491af200bcb4e4d798d8a002402d808b104a1ccca138d7906164ed476b4d798d8a4ed47a44d498012016c7708d9b1d723e140178d489ae3362c7318e550106398c37e800900ee01e46c5805b1af235c46c88ead1c3200bc04588250e66509ca0d830527663d426b8c00900b6362c041807900ee398c37e8d791ae236026bccf411b363ae4711802f0da223fc0458f8d104a4e2c9d940839b16002402d8e6301063d0476b8dc11b2202c4707954d104a1ccc41b943b1d5a03e4182830d1e921b84a2740838012016c04185030d8654cc36185031af250d477748bb8d2e12fa041c00900b63b846cd8dc9005e373c04588250e66020c711807d1d7209e636889088107398c7708dc91b3600246e788bb1f0a1bf402d802f011620949cc82790d66362c0118085030623f40418f8d0dc24f0473983050f261cd2739cdcf00b600bc0458825106e52da13ccd8b0012016c7318d831caa022c413934704f23d0476b8e73108a3a1a13ccd831cc6362c72a88c90012) (q (ReplayFast.packedGroup 6 0x52d622694b4ad230d7c1e355eb818657aab44c22500ee4aaab3cc941253a36d2830d11720c20c5489956718616465ab34c85d0435591636b87f88fc30e943f0563788560be2758c6271d61582e09e8396ac0b18d42388db5032654320ecc44d03b24b0a1c2c385086d1f8623383ab061e1f82afcc94b104236f2af8c13d03d157ae4108d5aabcb072c80c55e386be577e3ce83c8ab971bdc15755c580e606f294fc2c3065e4bd4078871b253e391212ac2551ac94a7e94f9642ab7f1e746c055bd8afe1f5aadbc4bb0b0956b63198e58ab1f06cc1e542118c4e0842aa1c63726f952ae1af94ab258e1f44aa1558d88be0f642465585ad0a2cdaabfc6252bf124463218485122155e64599358aadb11043eb556b8f561fe2aaec43f087a2d82aadc7232aab1cc48cc554386be4b1c23d87d304f954ee3bc816d073954d636e87aca6cb1ca49b255338eee093c1ce48b5916a5982a97c24d072d54b6241872906621b9478a552b9dc2256aa91c1a509c2171aa8cc183078d544e6e1950da53e086aa76cdc32b1e086aa68c5f50c0a155aa64c8b3091d52fe11d8f62a93f1194a4f5337ac864cdc72254b9a54a5792a5bd2ed1ab552d695288530c3a356c3ec80c30e125462a57c5f32c0952b63e982c7086d52ae22a82550eee0e62a4fc941129a369e6d38ee0a91f0674a5f548d8e220adc16f548781de0822a30d3cd258551760cb95eca8b74a8c10d544d8ad25032a25c0c326c5511e30e87d8a88b0d644525435a54a1f62a12c1f906c24b127adc61d089a509410141078de63d6a082c1070209509e0b79678a84b4bb495c54038c864ad29ffc82326b14f560ae816f00554f3696b848ea7974a8c24753bf815a060c0f453b388c2118c5e7539784fe07aa488c91100f2534233ac6730ce94e46215841d08623d029c7c42b083a0e62082c10500554e360ac802aa5a7089496981bca7172c44675818717c94d7e1af91a8a5bf062485852cf8dee1f32964c3630ec546de22f848ea35309bc1e44f9b8dee1f227c6c6f726c13e261b1877326dd3e16123839c9f031e6ca574f6f868a0bea7b1c36100553d6e3bb87c89eaf1ddc3e24f518c4a131475a85949e9b05b47514de784e2041c19942278c52115c6f3854b0926089c72e8f4982ba00aa7a2c0510a693d0696e94ed086d3cf6231845f17c93cd62308f349e734b5c2484f3588be31e2798c363086d3a660c98216873f3a641cf4f2d886e4b74163868e9e53095417e4f259a6e4df2790d2a309113c7601281bc9e3336049d987f69e2b190c24287f89e271864964421182e60842780c7290d1d37263138dc89def0b1c3834eef8eca3a8a774c45f25b13b86411848c9db74ac4a524ed78c6a0872769c46304393b2639387069d8b060c0f34ec189020ce275ec4571bcd3ae60c9863504353ad6302854e9d6311540b98ead81de0842754c24f05653a8e262859a84fb1a3c3d0827d07913a6621583008f431e5c3d0868e9d2b115c2494e8f848e0aca3a7c46f0e9d3a2e22695ca9a8b13d46a24e8780c23e6a741c1f52d2139fe0308f4c9cf71404a224e778a165092739c0412a19399e35295129cc713d4a554e5d802a500a6e2c7791b893966237960a9b0f18b46c34e558d2a4fe2484c6a31211394623f96449823111c6084e3b813259a2716c1012ce138a631b95c49c471114adf4e1f88aa578a2acc5170ab115f601f857c83e7019ca23412f83e604ba1aec23306b9201e1188806858308c4160483d895e20f229cc4af0a71372e1a28dca9b8718dc6e14db588d636d26adc44d1ab5387602095349c3301bcabc4e15869a57aa470c61911c1383e286944a9c1700fca5645bb8dbe16ea6f7c1df2c6d37ae03995849bcf189cadb48fd80da23f26efc47725bd23ce43f938e8a9707d4479422783ee089a275c45304190e26359854a82670e240994081810213aa6edc05727fd373e23892a1253a373a6e8c4772cf9373e31b8dc304361dfc0c185c49b97120c394827325e93726249820f01724c8a6e2c35f02e6377a6e1c4710fc53706226861d10a64a9410195df257136f630c8149089a080a6dcc26f27f536d631995ac9b6318ec23f87f49b4f18dc950929d04360eb43f14da18c5e19326cec7790b31366e071963a9b330394b324d978f3a0f2a6cac62d0c2e19326c8cd991b2e183a4fac0b1006e27d26c7c635030e086a6c6c64d26d21f8a6c3c5cd259d360e23d958c9b03190c24287f49af31de4af84d71833e11f41e34d6588aa35926b4c45507fa091c6b2d5bd2bc5356e30e82049aaf1e6c3e34d538c52083a3ccc79928b5353e24291a88a97013c17a825a8a8315042a5860e9a931abcb4f4d45806a1a5c41486c30d2e500401a891512264c4c9cc84c10ba20efa6a0c0330d3220a2099c1332aa934ee0309426918f4c4c9a388c6941b14aca434a0b80e604c40ee81bc94131b7c395490986fe0912464c0132675202626285348f271cac3cd95c08eb30ea4135460d80ee042200dc01b0c1a3502364c07128b9183673186c9012a13bc30680091e8a15242a6933b0eb23cf479c85051e291d663ac8f1d09f23c623acc4f309e23d5a37cce4b1cb213cc72846c98c1a025405586c88a431a9429046c983f207ec53d8a7f005518360098045001114860208758885b1b440378733279a09a2041c0410d4a) (ReplayFast.packedGroup 6 0x5fab80c7712e0159be053966eadfb118431b834308760adc72c895312b62214bcb88232dfa0dbc24557c188ca118c60757bf88da363abbed6d712ad53a699081eca88f113442992a51ab6511c061977c85cf0b9ca7457bda5ce1f62bddc35b2f2d5b960d1827b079930463888c10a7175b949c5530ba61635fabdcc08d10d24e4abdbc3f104de50c46c157b18d66096aadfc07d265554ce6ed825b0d66153a250c3fd2a6503a6074816304110f0624295bf066e06f2173cd8108a612842428643044a0f04b4494d30fee07d43e797b1086e0b3c1738209066e4d42bdac23b004e00840dc83d0af67096c02981ecaf6304dc3b0c76106d522661ad84691131568622295a0af5f101c0f555a18c365682bd6c1ef03e22d32075c62902c603aab95c1992e5522e645c8db4af5711041ea88e12582250abd4c7792bb15e9eb3c92caaf4b2504965548788b2521a10bc185042d0c762288475068e0c72bd1c8e11a391f9e23587e6ae4311ecb90572588860b4c1bc836f2e490e0e21d8382af43014c17c40eb81d6082abcfcc6d07aa31e2bcec4410fb15e6e3ca856f0b811d7e371875eaf3311a42388ceeaf2f0adc221880ea9d3114ca7447db888e1f6abcac3f11b715e4e39886e8aa2711ec13784710c6e36e4a8983c8af232214407837305bd5e3e388844b254a5e2cbc6c5eb0fb15d3697e86fd2e995e2e15b844b110a203c1b7948c9e730f6c79c8e22adcb5b9459640ed849203b2bc4c24b05f15e1e1f78d70ae274414961d71325855e163cd9428af071e743fc578187ae0ee2bbfc45106a2574abbec70905f9569623395a4aef711140a397031c455de63d5942881db03b417c56ed88e25bb2bbbc36707915dd61a2826f08f64a7abb9c34504de11ec97a552b88ca54aa2b9c5730ec54f8623593e107755dc6bab87e4aedf120434186890e565b62bb6c74523155dae30e975aaed31f441b48436aecf1a0c344872aaecb4a8494e9336aec71db430c814b25f1202637b88088fcf18cc3f3563987e211441a89638aec31894b97d2c3257204f4b97571ba5721dfcb8d575fae1e4bb4470575d8c8250a2babc44d2ead5d6e1ed96af1c455d6612480a305655d5e4a9895b2eab5c6477057538f461f2aabcd7192af15d3eba78d24aea3092407682fcae9f1c8c64a574d8ce61cb2971c47725c55d2e22893dcae9306249f1574786ca0f2aba2c8670e663862ba1c45f08ca33bab9cd2a1253a3914b2180f12e715d061f883c8ae7f1404368893cae7b15ac3d6573b8c6a34b2b9cc71b06715cde3fb832729a555ae23f956a893f11cc1f4849eae6b1b6434756b388fa5acab99c6f70561596e23d826f06960fa4b99886312b2370cb21877f0e36596ab99c3e9069611c431b8e45043603c40c1972dae5a360ab98c7fd0fe95cbe3b292a8842f11a444a92a1076e085c12e80f1065d5cb62158db883b7076c42a5719889a5c62b95c3651b715ca62b6856b06d50ca621b82cf86520b3ab93c4670e4618ccad953e388d61e1c9f18db4ae4b22b44a687d4ae4709ec19743c387860cba9ebc77127ad0c7e18f9430ae434a8494e94ed08564cda18ec2c325d6254c42e933686330c742088318ae3f1ce43ec571dadbe18149bf571b8eca1f1ab8cc853254a4b0c1bd92b8ae2f1dd43b88f00ae2b1aa43be571386fe4ae2b88c7750f995c3e222861b02a2080ab86c61d02a2589ab85c8b32e13117c24652eb889a187442992a525d54cde23893369d7311a475c52eb9ab64bac3ec57078dae1eb2b82c85304055c0e42a8893070122660c986350772226410d57018eea1a3ab7fc5ff25555b16b6288b0adfb10f416f4f018e4e3c02b7dc1af1a9d5be60098178adef0e6c0298398adeb18dc238821a9c8b11c472256f3899a05d498f56f18c4a155c302859caddf06ec85856ed891a4a8caa156eb889e58f2b74c94125715b9e16480d92345576e3b295daadcb06240c28c0aadc71c6c0788332adc315a4b6fc4c5263d5b760d788d4adb71abc38c425984b20e72a95d52b0fc95b6611c823706615b5e40f874c924b24943ea55c3ac8611c431b95c2adab1acc38c47e78f0e1f9a45fc7d3117d5b4e2b48625098a165233ec67d0e315b4694e96a508d207c4950929d1c8a0ec407888a5056a0cd2b67c1af035200aab66c62525510ec623586371b860ec410d4f318fa23cc2a97c04d009e0e72a13c04d2a5d4d36312934c859f02f416748b5916a213a7a4c62908ae509a74ac5710c1d213e21e848e83b7213c0ed454b9d7a115c0fa86292a06152c72e8f491d295b2e11a823b07315b260fa862925a105ce3bc862702e553b631b847125424a74a7656c788fa0f220b9c17325511d3e319855b0e9d5b1694e8dc2ad6b1acc97e4811ad6a1f62130c465091d097e130825f10215b0e03b81b6ad831ff4adf56bf8db64caab5ec64104515aee23c87fd2c915ae6960848ead6f4b0495c558f86be563a18dc46f0e460c6ab5ac5e70fc95ace32081b304515ac641089589017202c04656458daa5912b57d2d709193dbe1618f6ead57186cb5556ad8c3610fcb55c1490405582e11e960aad531a04343872a894311dc25056a78dc21cb2a89c77f0306544ab52c71b2c8541b622692c2a0ab41b41d69054ad4715bc3ca877325915a863fb87b71e295a7623886372a1a590a94fc471253d))) (q (ReplayFast.packedGroup 6 0x24a693f92710a262834812486bb0c61ed418084ef291635dc1d486f506f21a8c506886b099e15dc45083dd039e5792450c8a1113e24a4399985c9aef43cc87b8513141a3ee2464c53b0b2121ae016805530ea560a3c9c301096613bcc3186f50f721ec436b87b508421f443e98f7f1f4a3db4347851309f208d411b96cb1aee3d547508ecf235a522c1bc87a31c6a0ea450d4301896613bc37a86d70f6a151c43595291b52232421484210fa210cc3e98dd90f261a3c7cf8235046e15141808ea11d9e0ce47cb82dd062a2782464cda910d654a4277948b0a8e618c3d887b511923e8c7198f7d1bae073ca9e8ecd1b5635d41528075001136ae1d4802f1d0e560c77a82991d3d2326277886b1f4e21ac27786d7119136a643585470f6a36a4a9e90409b53151c3da904d30c613bc435948b205a073c6d487b120a636ac1d48fa7005a015cac1903e9f4f3e9c37a87b10dae133c2a1853f0b2261a27d3c5b92b8121ae2a398630f621ed47d38fa9053e0a942a2886b20a6412481f904520a241041bc86a30da20b6412088670e6607cc089902890d73ea42a2829f054a1ed43d898631f4e46e48e891a123d200e416b824310d620c4772811320e546e67d4829f054a1ed48dc9138a72b00e416b8ee510ee20cc330886f2a49494e83f81cf20b546e688a916d00720b5c3688877022641a27d4cfa90f6a4614280916c9f531ed47e7487783e63b9441888769f4f151c1498287051a46e492985451f4e3f3c0eb91849f4f3e9c019953710d621bc41883cf1f52018c0434fa98066481c82482d7272a021a7d3cfe51f4e408412182d7007221acac1883107463b947d494fb0e76408a929d27f204a1404933500fa01e494c92d84fd24d9494e280851324a5403e80c900f09f24022c3ad875203207547d6587583ae074485351b99fa2471428091b8b0c3618492992370a0a496ac39c50d006a479c9098e8721ed61c691b850d24b561be83f850d20f548f691e8ffb20321414807523db0de144c286923cb0df491c284926cb0db61b480c84f7248d61b627985011ff56186c30924709e249b2c30c4d109f26182c21d843238961ae0728552b0d34aa42725867805e022ac32c0330115618e3da87b922994f1e36893c6b0c348f42799252b0bf0de416c8240a43f487c92691b321ce475c0e783a906f20f72c2ec76f0cce5482c2dd1bd244e49dc0209536a78b4f14122585986f24912c2bc075268961562428224b0a74a946af53cda79a4a22c28c5cd1b29594e23286332ca60982ad1c6212b45613e310865a9fbb3f6c2798fdcb09b0d3c252584b8c0a17dc2ca58498c4a1652c23c11d09495be600f96f89fdb3fb40eb850d243d3fb67fd8fed09e6073c804948b1f71611627b81cb24b6522c87b464ba622192ac21d1b909e646ca479c43b06861c444795841830a11a4bec583f8c3e4aa21cfc455048e0e7ac1ed06d2772086ac1dce232772363aba4c35b2e9160e61a1884eabb30d7c1f295d8b06f11041a187112bf6213ac1ac343091560ce9bb8650b0630f54245582f8db21392c16d3690ca160ae377852ca7cb0adc9f28e58ac3b23843b6961cb0531114101572b88de36328fdd1fb0a1e140c8fa55e387ce578ab47c407259d39ee0198e7a9cbb07d472e4e9988d23a62a2ec3ef2e553b260ad945c9b8b0b2c764490988ae37122ddc03d121115ce222968e86d30da42b9443180fe16ea20fc43100361c2420f82fe90e701bc43955fd888257f2ad9c46b2b6552f603b94bc91c718544714cf3b05233cc2ed8b14b053177c2ec8b18b02711ac6375769887e604a354c1f92ed109563548254a6d718bc9b5864cb04f17542ef85db1a29609659385d31671608e232846108be31eac10c6ab0a3a133a7f8cff10a0e4042c0fc3992f9f51ec1cb51e1a3c25f3c8e6581d88961f5ac0dc44904096066b589288b02f10641e55815a6b22f42a1ac441286954ee1ff953ab0275abc102551582b25452c08c62f0c6218b4606580f88c6363a94dcdc11ab610ac94d539f88c64e7a42dc85b0c9d6036373868eb01753b44a0520195e6177c62851fba3f613dc90058098c5e4deac03c43f26f53f8e7f18fdb09ea3f72c02c6050bee1662c01c42308320e62bfcc2352ff16006232936cafff075cac153cf889e4f3a108c457042153162b694c4a473143c91c57fd81865fee21f8204aff308e417d426188820982bfbc709003554562b89514afeb1aa43568398afe71aac26755f588d657d41dd57f1afe22c642ea8d00afe3176c2e68b1aafdf1194b5c4d8d8c5e3632bf6c4411bf15f7e11a97deafd7038401554c586c25312a8ac3612a290b9631882e504315fa6231848eafcf1dec1cc57e59e2a1214a4582249e5b115479657e388321fe2bf0c0ab024d4e36026938cafbf08dc154524fa49e49a4281900aafbb11fc3d39776afb7064cbec485b90b6086abecc63105ca086aa71c7cf06be538abebc06b0eb15f5603b80792d213d8e22b81f525ba3d8c21b57d380ea049abe8c30d06124482960d2c109214786186830923c15f3e18a920cad731104b5c956c9aa703946a95043a0860b748d257cd8c62118cbe5c64f10b60872be4cd370439474e8f791d3061648a2be3c5f50275102e318846308153c7600e8f1ca66f4a7495082c3069211ec99b57c58c4e4a2abe1c01f0026) (q (ReplayFast.packedGroup 6 0x1f3c3038e131b5a3884038902d1c623ee470d85c300de1eb4a1686dd1c553ee63e9860b086a18042fc8235096a1b8c3af8fd10d661adc70b8e271f7238ba816ce210c02181c3bf83ab28d617141338e1b06165364715500f80d65484a0d8269285a3c2c78883051fad36de1428e3c81ef0a1414b829b1fda3b4477f8915262603dc35e86c5207a3ea207bc285052e0a6c7f68ed10e661f443e7900f01ee52941d184d91b6e409637185bf0f5936de9cc8733285a52941d18269060a1f443e78db70f5a1b749e48f4a9b6f1f4c3e785a109b640b226cc29b1c8e3fb439980911cdd03de80782851fda4e6407b84d91d5d03de142829b1d4e403c14b8fed1da23bfc48b88e9122a4c4c41b8049085210bc11a9025079240f433980f71bc236dc755851f0b9215dc86685a11d6e07542f04db7a8ae3ada07bc6df1d8612d40398a0b03ba4ca4b468213015e03ec6db830d01ed40f614284b500921f4c3e885f90c0e08d47e8868f1d561adc1278ec71c1637840ee813129cd409625a87d30c1610d430085f9046a1b8c3af8fd11d6e1acc35b8eab1d7e3ee4763500fa01e13b4812502d9fae3d2a812c2851ca601bc71e500f850a0a6c80790251c7940a614d84b5053e1f4c3e882350dbe588c34750259c8e0eac73747358dbe1cd2807c0ab050a0a6c21784290792335a768c733085210bc7528ed10d8a51b4708900f122a4c4c81283c91de20eac04894491db23b7c8148ed50a3e335a814c0010092515c99f93a71bc615dc776839503ba4faa812ced1201e245498993990fa6182c21a86010bf208d476f93c91db212d4371875f1fa21acc35b8ed51dce3ee4776500f846a403a7f6c29b052e0a1414f823512263fb47718ea51da2403e8078ef11dbe1b14a618eed0fa6558476a9437120e3b9c36e854520333bac39e8edca01f1b1437694370d2e3b9c76a8fd10a8a3b7c76e946b20131cf476c86df1dd53fb614f82850536244c77f8e5e9faf1b7439a4fd18fa61f4411a84b30d721a3a7dcc69b0af612f27cbc3050e693bfe3e987d1046a3bfc25a8f970d721a3c36f87450e7e1d247d6cf910a8a3d927cbc4b50fa61f4411a8f970d1e1af436f94cf1f4f1cfc7954f978d661adc7cb86c50e8a3afa7cbc74529863e5277fcf971dfe3eb47d38fb91e2e558479f4fb99b561f4c3e7872b0dba3ccca358f1e9f5b3bf46d58ef89f531b0c3628eae9f4f3abc6d58eaa9dff1f4c3e8823509661ae434786dd1dfe1d1475f85450e923aca77fcfa71dfe1d143a48fa928d63d1c2a28f3a9f5346442a28f689dff3c449fc86930e923bfa7d3c7450e923db27cbcf971f471cfc7a54f978e7e1d147c88dab1e5615147bec7491ec93bfe78385451dfd3db67b985451eb13dae75b8edf2876371a77acf431e4613dc6b14ecf8d2e1a547974ecd8da207cc95880829d4301241554e9f85b24e4a719c0692945376616c8c4a9baf0b6481e4dab8d2e13d4a0046a18af61a843b74da98b4e1b343c743c388560f0a6bbc72326d935d6231863126f524a6225871111c5232631888e2918722cc45b88a190a64a94457889f83024ae2435c14920da4c44c2847b988f25cc23c9c63d08ee08922dcc2d92f710c0622a92c5295a1cba002c7b5000a0c04149912486030c0427798630f721ed42dc8fed248e611480c45b98f6a0c042dc8667b0da61c480445b98f6a1ec4c318301000a61b491e85b92a523f3c01a850d30de49fc8f39581050e209c8e293472a6d16e692691d71ff648dc1439529236641ec019958110d254da002c7b5060245743da87b130c60c043dc80050b7213bc28684f30cce522c8049267053e1a842bd9843008254dc43788c30985199e3da87b130c60c043dc80050b7214343c98667053e3f3a3c9c7b50f62618c18087b9000a16e4279850d24ce49c4c2b90248ccf1ed43d8986306021ee400285b909e615ec333984321da0de43c946678f6a1ec4c3183010f7200142dc857b0d421434435804106f254dc3c9886710da43cc7dc8733125a54a4152876f20b6436433381f290d71ed427786d709d23f422dcc25d09de491c93f926d0b7261b480c925b006a6114a45952921ee61bc1d498732b060a648e245b9853e0a948e29213008254dc43387330b72522c92d86d103e6211e089907e8b7354dc433873321ee23dc1d4806b24b6560c13295290612494a002c4ef0ab648f4c30829f054a0a4c8d6948b0b4216e4002924724fe471490990f700820ea4035953710ce1ccca16826524fa0c24ab4907e800b141492691b3243e439c44f83a900d6073c42380052b0516e68eb850523cd0c063da83010b72228443591e69143228427c88c9201e0a4c8ed48c9941a144ca9e8fd691434774435c2932a7a403a2dcc3010f6a16e48bc4793839e19922dcc7b5230a1ed42dc84f922d916e618087b10f6a24a443585b91ed63df474f8513053e35d22dcc7b50f620c043c9892910d613bca458d7730c61bd436b8a0d114240648e281cb046a551c2bb866506f616e485348a18f6a1ec41808793125221ac277948b1aee618c37a86d7039e22842899109046a551c2bb866506f642942dcc4e5096616e2450c793141a1ed43d88301125221ac277948b1aee12ccc3186f50dae3f4411a95470aee19941bd8fad09ca16e63ca85b911921a3a332c3a907ba227c45087330cc9) (ReplayFast.packedGroup 6 0x12ec37486cb1d5e3d1c03086930e6e3d2c36e88fd1ea51b2e7e886b909661f4c30584350c0217e411a875f0dbe1b2c7ce873723211b2e7e886df09761b2c7c88ec30d26018447ec9370a2e228a365c4bb0e6e1cf447f8f6127a2151c43d8d9f079e00bc7b984e78a2e39fa26cc7cf2d5101ae21984290e360c2c19886f7141d00b6024806b053200b46a88ea71e0a384c03086c509b23c4427386cb1df2533c48c83cf0dae073478146cb8092354414c8f0509ce01843e9860b086a18042fc823509661ae43af8efd29f2180411a84b30bf21f4c30584350d721d7c77e80491aa20a6478284e70d8a23f478686cb05da50dc78348fd921e3c0a365c601046a12cc2fc87d30c1610d435c875f1dfa35ec6f280310d163c0a273c50f0a063be477e86e31fa11366024802d1aa23a9c0308e1300d60a64782941b10f61ccc1e7891309b2139c28b8f0289cf39547868d7b1bca00c4aa244d980d60a640168f05009235441768f0709ce140c26c8efc89cf1dfc36584d991ee1cdc785402d80d60a64024802d09b223f475d8e2500c21b3c9e881cb10f60f3c49e8f23006a02342778ef5126a0db427383532cda096c7c586732abe242a273c01300a637dc2739418927b0a6475d81cb06a6376c1b6893491fb01ac47e87370dd2399247fceb31d56151475f48fd805a01ac26c86c10dd223fc75f8e0d1d861a4c50486ed12264e6447e893c9413140c49ec8f71d5d23fe37486c100c20244399891311fe38ac71394370a0623dc70d46e98fa61ba247fc061012221ec1e781cb011e072c030809110f60f3c36b85170a06228a47bc7d30f9e2822451cf3f1e3e3ddc36f8fd089b30a640248d631a9634fc26c87591ad61b7c6ac88ff109313fc6b047598fa61cdc6b386e985da5b5226cd41b0e66244c02487d30fa21f3c11a8fd11aaa36ac6ac84b50d1e1acc6b3873707bf1cac6b5402d80d60a64024802d07be358c6a58d3f1ae61b14a3686e30e663f444898d55270a35821efc4b50fa6182c21a86010bf208d41ef8ebb1c1a3b2c02f81cb0dc61d7c7e886b71d563b1c36b8eb709b2209a1efc3df0dc63e3c718946d039621ec1e7808f0a2e3dea36bc50f2aa10f7e03084b50fa61f4411a8fd10d1e1a4435b83df0dae1b1403087590dda385c7178e2109b2245236bc3df1c4a3c8c7c581cb006a02344138f7109b34c4c70743df87be3c8c2868f7087bf145c2878f1e805b01ac14c842f08520f1c024802d1fa203dc7d886d707be358c6a594bb1aa90f7e36b84d907bd1b5e3e887cf1c4a38c470d8e171f521eb42d084db285e36aa26cc3a90396136447b946d1e8513663e887cf10f221ec42483cf284602342d080350f5a3cca1efcebb1c1a3abc75581cb0d2e5592016c04900d60a6435e802d1d76352c7068eaf0a0613641ef882489b3072c281808e87bf4e649fe8eb6805b01240358299005a1b747c78d731c623d4c281946d03960f76aba887a805b1af40248fb100d60a642178429078e1ba401683a91a7e389470d850329f21362016c6010c0e170c35e94a50e66244c43c88a30ce60a6402487d319da13641ef8305068a1c6401686d71ac635ac39b8d66805b1af4024802d1ac650dc6b3402d8ce61af40e5893d005a0f72676c6bd00923d0c67694c31eaa1ebc7a74ced9ab2145c79f43df8d7a5294399891310f60f3c43c88a310920a6419d804907be136236bc0490396140c1ee8ef506da376a016c36d005a096a26ccd3f1c4a140ca618e350f5e38ba1efc3df09de4ba21efc7cf0dae13646b58f870396140ca1183df2ca6337226cc7cf0e4633b426c8cdc8daf31c463b84d98b523dc42818d6080d7012415886f1046a10bc21483c700920ac4356806b0fa61f447e884d90d1d1b2e7538e131dfa23fc78844d9896a03dc37b86010c0e12d42e5842f08520f1c3e78a4715122a3c3c38f111d960ea471840f781ee358479f84f71e3d03de07b8d550a023c5a07bc4f30a1a3562035c7d30fa218043e786d70f5a5a5c3474049850a0a5c14d806b09de03dc02484d92b2a10bc21483c70fa218043e786070b861eb436e86cb1f463b62365c4ff1b6d136602480f700d60a6c14b8285053e1b2c7d484ef04ce136479f95471dfa3abc70d8f530b5650646f685930f911b2e024806b09de180430385c528e90126024806b09de1b2ca4584b501ee0a6c14b829f0fa61f4411a87c90d6e1a3c36f8ed10a1636da768cfa71da9012636580f7052e3f4436f80491b6f3b7c39f8f76809310cc14b86cb1fa21b7c03584ef00921ae42e4829b291603dc14f84210a223b442a2854705fe36da768cedd1c331cfc7b24db7a6c2096a365c29700d61b2c07b4dad8f3e1702365c2671ca6136627f84fb1dbe1d147b6426784ce13d427f8f1e84cf3cfc2858f1684cb1cfc7cf40f7853e397a035c29f01ee09940358f4284cb03dc14f8fed0e660a1475d82971dc64e643e7806f1c3251249e3942d060a0e8c26c85a128663e1a035c29f050a0a5c14d80f71dc612d47f687331e0a3aec0358e250fa6182c21a86010bf208d41328f870d960c2c1338dad07561d7c7c74dad9f0e3b8c359873b1f050996276902880d71f4c3e7806b2a420ea4a1686bd04ca3e5c7c340f79fda1ccc14d8297050a1f4c21487cf085e3b4477f8915262603dc1e38db70d8a50ec80787d10c02))))) (q (q (q (ReplayFast.packedGroup 6 0x74404644e78fa61f3c19196a6871b1c8c68940499e7e3dc427d8f6c801b249c495890310620034065402d809208d4016838d0d661b9c140828709ce3b8c77387d30f9e1cdc3958eea89cf08d4016838d0d661b9c3e987cf09ce1d1439f872b1f2101260248e52871b1f4c3e884b5301901260248d43071a139e01682871cbd0e3601682810fa61f443618503071a12cc35c93c109ce50dc2bd86930e7e3eb2349cee70a8a3b722bdc7490e7a3baa273c5030d86018c9f6438d80c6398c1c68f2f0d6e00b41408ed50fa21f3c3a28f270e7e3cacb54969e89b31f443e786e5078a1eb21c6c5030d86018c49e426580a65522016ce3d005a01246a140f79aba14446b0402d81ee00b426c887526260e3427380f7071a3b3c07b84d90e66244caa78264871b03dc132850309b21ccc489887b079e00b414a838d0af6524c776457b805a03dc26c887b079e1ccc48982650a060e3403098670e8a1a4c4878da50af60e247ca469381ee500434a8f78871b1ae43e8838d0efa164c3de875f1efd099626c8733122621ec1e78875262603dc016829504ca1a4c3ac475f8ab23812349c6931fa10996132875989ce1d6476a8edf1c1e3bb23accecf2ac6145c287873f1145139e3e8838d0d6e1df42bb87bd1e6e0f7e34b850f28a509961ef84e70f7a09921efc54507be1d6428d8ed88eb30f7c28d87358e8a3d1a1efc433084217e430395470a8e166417f83de8d271a4c3a490088d273b7479d86df1c3116fe3a48f1a89b3018407b802d052a136428b850f0a0616fa132c26511ee3d522dfcedf285a228a26cc0f7005a136434987bd1e6e00d42df469381ee1364349875900c200b414a80f709b2390c48c83cf12264e64a16943b0d8a52941d18d3b060a3cac6df875f2836385c03b87351e2e4f1c2d09351011600c46f447358fa61f3c39a475f9e561f4c3e78fd71e651d6607b84d90d261ba601a89150d974c4c45d46939d9e558a2dfc6970fa20e3435b877d0aee1304980956289b300b414a84d91c85139e35c87d1071a1df42c98de30ab23b7a26cc06101ee50b426c84e71ef915ee1c68a0889cf15ec07b44d981ee0184a1684d912320f3cc3384e70af734ec18293f489cf151c6d144d980c250b47e886b9096603dc016829d0fa6182c21a86010bf208d426c86dd0ebe3d2c7bb890f0f663e6226cc74500c250b47e884e70dbe1362273c5451f2113667e88d3b060a1f3cbc943df8716376a07bc02d053a397a035cd7b0f9100b6035802d1cbd01ae37882350d5a0bac14c806b1c8e01243e987d11fa21a3c1ef8f17006a03dc26c87b51ea913667578f5327a221ec1e78e7f1e7d0f7e30084290f9e10bc30383df09ee139c1e484d90dee2a3c52387870b822a2226ccecb1de210cc21486f709b20cc47ce830b141d139e1ef84f70bf2181c3da87b10dee16545428f7f0af63e921efc3df1e661ed479b43df9d564f4443d88cd28b23c7a035c02d009208d46b182990d5a1bc47e88d5505d61f4c3e8868f1a9a352c3e987cf09ce01ac1ef44e7897603da175c7d30fa212d4b9a402d9c8e00b402486eb05620bac2738d4b1aaa1a5c9f78d590b7e00040338d3909da35cc1d586932ac613bc3ac95691ad51a4e0248d730d2e1b143e8891512264c4c49886930b421e3c6b087550a16515c6b784c11a7a1adc47e469380fe012447f931a8b7f01249f78d590d8a1f443e785bf12261ccc04894a51ae60e8c81245bf809255846b044e785d6139c0318e631c99139e17580490dd60ac4723802d046a139c75580610b7e4f4439989130d26145c78f46938d8a50dc3748f268b7f3c5c3e887cf1e661a4c2df86e329161a443d684ef2999139e723802d0d2e143c365890b09ce4c4c48a86ed2ac63ea42768eca89cf391c365850f0d2e139c1e789192ac620a2273ce470d96143c27389371d8e382c6f0493780c233b436b44e78d2e00d428794530aee00b472386cb121608d402981311052018427386d7038605f41278e530fa6182c21a86010bf212d43af8f7a9217143c34b86c10dda245448993130e664f44414cec71c1e3ada365c50f0d2e00d436586c10dda245498984be8d971adc28786970fa6182c3e884350c0217e411a8829096a1a3c3af86bd0dda245448c9313079e514c36588fd8aee0e543be48298a1e1a5c01a8eaf2ac624641e784e71e7d1b2e7658e0300c2074436b46938fa6182c21a86010bf23ccc78b84b50ebd0bae72380490dd60ac436588fd1a7e00b4485813105d624dc41486930d2a1ba47ca4829805e140cab188291232070c0eb83cf10e6553403b8dc69a7f242c2c98d3e926f24dc3498695141336942a68f94926f391c02486eb05621b2c47e890b05d6140c9f842eb9fa23adc49b802f1b120bac6bd8ec7121e244c9cc94591d961b74761873d0a8e3aca49bceb703ae282441482ed0d2a35ec763490b9216378401886e91411242e676850300c63f4448594510a0600c46fa8df128d6380c36e873d1bf9242e67689370a8e242a69fc4d10dd60124aa385610a6533b60eb81d11be9282675b8ebf03ae1a4c414493da7da530a49bc50328d1242e01780311af923f636580490dd60ac47238d4b00923f446b084ff28d635cc36e88fc80af015c9d446cb9fa2012437582b10d96356447fc6df11fb1d646b546cb80921bac1588e471fa2) (ReplayFast.packedGroup 6 0x1fda325c64b2e1d36a62598da922b9222623c88889da31ff4acd48898ffa22221e0c3c130a93b3e2ea81872fb13b369bb848c9d674c44b554ea78c62274274fc46d3075399697c894d081e3b82194c36b065138d607285509c6306148414e2b856e0cfc7454e2587c253d2707c44f1c1d3886242967c9c3718a4b284d9786be11fc6cb4e1789ee3f1a43fc44710fe2382709d2d70405383e1af83e107353836220958c9c1711dcb194e0587fa3e126fbd3110ca12a960788218951f11bc9b54a89a30245041bc910a8107020c6fb8a7e942723ec477d2a511c121e623f95e2908f060c943478b8c5e585a366d3690c911a863da8f148d0f0d1c9844681a60a1c6232bc92b2171160654491fe895311dcaab41f388ea4eba041c083095213fc0f984b30d424552254c4b303e612d48a741f3810613cc28584b50d42458a041c4b322a62a3c04184f122dd020e0418657154a0a7c8e28a8f095207cc0418657142612cc92392790b02211a254c0830cae2a9414991e683e7195c55282a52259020e32b8aa5054e0a4c14f82a5151e12cc3dd87b5010647e48f791a5239a483c908804100de1b32041caa50f6a1eec32b82a705260a7c1528a13151e12cc25486d100de1e2c3408875268e020c8d8921d248a1a7cc2f40838cae2a941528293054e1ed45478a13053e1eec25486d103e601bc3408875268e12cc3c58083022641aa041c2d901051a063438681285a09a4182887901221cbc8e948798d0e1a04397927a8f1749048de9191244e49dc02086cd9c1a02420f9ca8f1426195c552829f05260a9c3dd87b509521b4425981f310ea4d1c366985b24811b365478a130cae2a9414f8293054e1eec3da84a90da207cc43a934709661cec366869f05b209042c0985924391b365478a130cae2a9414f8293054e1a043dd87b509521b440f9887911de1a1c8d391c123860eac8df87550f161f74395458185b23b32254c4a9096647548cf91df23c6479411686a500823a7c3aa86cd0b02219a69fc7af0fed2a66240967c9427152454c917b0cae04740898a13151e12cc14f82931a7e44b4819911d272a442a69fd07920ea41f4813906b20de4cb4ac383052e89284e54c8a8f0cae12cc38d8113023a45ec14f82930666284c83c9075204e41ac837958700de3c3a509c71b23c2284a552d17b153312cc54784f522a52a3e25a9160935f0b5c82549a9a3f213dc8ff49818c7e183a42dd80326b91be61a98d688cf318fc4c046578966195c33c84f30a023efa33cc4b51f82195c25984b50a1a453a32bc4b50966454c8b084f71f89180e318846910b5160638589028a5b16044d742f789024aaa178c58105e2188c4d742f19352160432e86570c061be469f8a8f0d0e1a0433c84b5096619649ec852d0e5618e43da82f105ee465c5528a990e721d043919191226e594c5098719068e29b2178c6870d021cac25a84b30a5e45848b386870cf212d44d78a990e721d044959165225237ac38c82f109250bde25a84b30a5e1a1c33c89af1532169c2d7917f21721ce46f5917d04160bdc2494a8f896a12cc8b7915f0cb214b431c87b522ee169c54c49a98abe1be632b8a7e8c0707d44d4855f0c0617ec32c4657896a12cc5478e050df2195a702c4b51ca613d43508e5e8caf381432b84b50d4223fa32bc4b70972195432b860e9c0b2a3c6d4c4b522da13cc8c24a8f951e12d42598e048b0336a425984b5229e1604350915509fe454a6d4c5810d4236a427984f522f536a62c084b50d42458c28591608d4312d46d48e0b22da1eec00287c122d245ac8b0913d0eaa14347e0829f220e0de43504e0b9b5213cc70591849c1b4ac4a9b4e0b9b5213cc27b80050f761f047e2918123064504366829f0526442c88e804100de0eac76d95369b5312d4259915d229e1eec00287c122b2456c8a9913b0eaa1b342808fbf0526446403783ab1b525292702d14f09f2454a6d4c87911de36a26becd7d20d937f61af84552c1937861188233101d371e1a093589a7b207c3a545818b022a7c69e8a7e9b470d3c94a4a9586a6091c17e4981896a12e44c045819b4618746e38de1096623ec42992a50b0241b46ad92b91abe04f406187650e125bc454a4dc78c9e18ac6e34df7896a12cc37b80ad0a6137866f0856114fd371e25a84b90c5a18bc54c898115492a3e6e38a8f0966195432b8e4d1c964b426f8c8211bd304f48364de19b46371e25991509a7b157c69e4da39b4629fa6dfc85511b61612251c44f094536de232848c9b47156c25984b50dee14b269ec6211a7935f69768d5e8b03214c952906d0b024ae26a6c765027a3d6a69fc7cf0c764b4269ec4b709665a1c2a887091a73030c676d4b71abd2a3e259915c808b01147a245b98d3e16e2544d2110b5e434a01fc03f0d4a4c2c2614a858dfa1c0419a46a18d4601049e286a0948f017428a808a9413017c5044a0f80c600cc77d4a098066072c046493da3f63f8a49bc44b0e2218543ec48ff91fe45ec8b784fb22c124ae49590b50b5645aa495c5a90b4e4302485c69f1d3d23fe47f917109fe457a47fc51109f2458a47ec0410981233637287c891474ff47094831889a4b646af482987ce4d823d9c65910051d7e6878d1319ae58145fa47598e6e3d2a373d4c7274d1ade3e9843308521f3c39587310dc20cba349c0630062)) (q (ReplayFast.packedGroup 6 0x39d401687b7051e50ac1d78d471ae6356434c86c1093650046b089130b4e4e649cd43afa8560ebc73a87b7005a38e47378e531cb61a64a2c942f27f1126e4248d58875f145c2818f3e8623390c73a80f71e460c441d7849b0b7e0a842bd45bf8a2e140c2878f3f1e3e23dc7bb87370a8a3dca2bdcd6109fe142c6ac8d5511ee35ac39b85451acd126e36286ed12320f3c1dc82a11a850ee60309864875f0a2471e40f79cea1aec07b83118f7a367a07bcd5d1cea1adc07b86bb1bb238f403083d3005a0c44ab18915122624649a38733079e34ec23387b71d3a34cc0198245108a02341ad9797112e0ee40e68f7a86231aec35b80f71c7a3e9c1d783110d761adc71e86c5045e4d1c24d8904875f03dc53e43119cea15ec35b8fb90b7e03dc35d8d5d1bb238f41d783b30d8a0f4c3e787550f061bb448987bd08061ccc6988f9919ee34ec18884410e3b4e94245449b9cea15ec35b8fb90b7e03dc35d8d5d1bb238f41d783b31ac60f4c01687cf10320ab424d8cf70882122c45888b3254a291c6288345191e0afc38e8d2f1149291e15d870d2f1a229240cc6c5005a1bb448989190e660f3c69d8725057e3d9474b8d2f006609144228a47088620626eccd5d0d7603dc73a8fb90af61adc2df802d1bb23a5c761869900c209aa6eccd5d0d7603dc73a802d1c3201847088dd90f6e3a7270cc6b71c79384635f802d00c2529439989131caa37643de8e9a9bb31a641354d5d9ac61aec73a8fb90af61adc2df8d5d0e7a35aa6b1c57b0542390a35dcfb91cbd03de7dc857b01ee3b8c7ae8f710a260a846b140f78af61aec15080f69b9b5e5c45946bb9b9a3b722dfc5bf1dc63b7435d8dcd8a223b7a35dc5bf1dc600b473e86991d4a1b1430084290f7a1edc3768eed1de2245448993470e6616eca0d8de31c2204c40ef86bb00e60fc443981b71db255a49554d9f805a1a6434a8e9a9b0b558c37686c11d9503de07b85150a2e3d6235bc57b0d6e139c72146b78af63ee435b90191dc51ade73a85bf8c0217e43e7849b0f6515ee3e9833b0b7e1adc78d857a91ff39a439f8e5e8af716fc6cf88ff1b0a0a3c2bd4d858c0210a4955833b0d6e042c6c28c4a8af723fc7dc85bf1dea0cec35b843308521f3c2bd8331065e1c6c0788dcd0676386416c8e929b9b3144ae18bb88af73ee42df8d9f1dea3d8447f833b0d6e37646e68f430af63aec18492bd182e0b647a34ebb8e923aea6ecc60b0bf2042c2aa4dcd9bb237327b0c0951b3d3d0e7b08f5c91ff367c04a8fb911fe15ee2bd8f5d0e8e3e0a2bdd353067615ec7b04ef5805a3da26cfc5bf1f7200b46cf8ef51ece3d0c7b4d1c722113d0e7a187491ec31d147b04f439eba3e0c6b18f430d3e13f45074f6786761adc3e98f1a9deb0cec35b87d31dea3c6e35887189deb0cec70c87471d271d247c14d9f9f72367a70ccef51ec1367ea158ebe9b0b00b46cf8d851d25367e16c82d71b3d1ade016843308420be42a68a4e8b7f3ee472f85bf067639d43a48e191e3600b488487d30d6e35742878fc705a25b6c7b38e1d2626245472a87b71ed13f1e287802d0a42442235bc6b70c1617e42a846b782161ada791c02d1c713afe19d86bb805a0ab22dfcfb90d7616fc79146bb9f7239d435d87450e8e3d7235dcf611f06141c3de80231f0600b43e987d10d763e547e386bd0d8a1a3c11b8ebe9f8f00b474980410dce3dca7dcc7c11ce9361616d8d849f63348c3918c929f5b0e346444fa98b4e1352487d42f121d2436486933a9f4f2454ab1408387b6020a7d2c02308f60b0c1af92c7284a07ec20f942700565f54b914fa3885610741cb4f9f80460354bf54f9d804603749c14f9781a205da7c8d7f11f211ace01186b32d3d3e466818d070ba22c727c7c3e52a393e2e2d791609f0f040cb404f7f8c2a11047bf8f859b424dac47d92a50e761f6225ac61509693dfe30a84650c5e12d2797c6171b424ddc6db4da9a9be23ea54fc103090229fe16183490669213621d83db091912ce240884c80531e8c014430d8882502a178c40b28160c349b540239e5e12cc1788a9f0046200c6d446cd8aba1b3472c452d8c820bda259ca7f0a5a15842594db7887e36da79bc0f11e6d3df61a892e29e4f11cc7934f558c5e39626bbc46f1aed3d2e23a834725e93d1622892fa9e6f5f448304f3381c60be2797d62d0a593cae22496aa9e4f0f84a984f218696172a78bc3f92dd53c3e23793e49e175d9499a4f058c923bfe47d8efba54a24da77cc81b0fb13bd6016910905b23b72527c433149d3bae30c856702965872773c1032d653a9e790980e9c4b113c7124e359bee15ca33cc25b05650bde08182f6896f5ef4b2144b3896e12cc33c4a6d88c660e252cc461091d293e01682fa944711c49b5498788920b6c10241f3868e07ca33cc6291c69172e229849c804714b401186430f9e5b2225cc10329a512d622093788107603c9518df880530fc4b2f402380463b8429680290882111c51140299d4e12dc25980e50c52155c2a887090ab6238a011c0831dc200a401184b50052008c1f38d970cf206e225ac1b7130e12d425c863f0f36172a520d2a326b1274630a9840930f3a9c4e88987149e4a8c5204a4f94da38345274a41a6fa29642318a409dc31ff4acc4a59a6fa363c52c4edb8c2e10fc6ba4ed58c2a11046ba46a18d42) (q (ReplayFast.packedGroup 6 0x1cc2523c3ad0752473a052d0d70756432a04dc0a5013600aa521c7a3034e171a3c8c0350a1201843c849f585b6032a49ac0b9009a008a48dd2ab121b106410749078f3a36c2482c07b2679162e9c4858b0ef9204e3ce881291ff184c32648fd9282252c9508821043a23de83689f51ab523362b3862d0b65232e0cc81a31f3d231e046891b1ca9008e01192ac9147008c7964897804652fa434c02329d121260118f628f67008c9c647a180464f523ccc0232e011d6601196ce8e6b008ca4746bd80463c0235ac0232e2d152e011854a844f008c113410580460412358c0231e811a4601193908d1f008ca55460b80463722303c0230f311806011969e8bf3008c6a4427d804609f22f1c0230f4115ee011968c89cf008c99044db80464c8a26cc0232c111356011931c8937008ca5e442f80464f4a1dfc02327810ebe011868e8057008c01542eb8d8a018434c803305d652941d7808d07ae547cab143af8d320bba175c6c50d324eda13bc0612ae60ee2133c63f0f361fca006c00d0edd090630a862f1df103de2b3805b8c325872024c3af2856008c39a826700920ebc11b82eb0dd603dc01687d30c161f4430085f90c0e090488086c304ee10bc1b6849b0dca1a3c48386910bc6500402a891327324ff41df84db1c12351c02d806904fe0f1409881dd1b660414994449b8c0e182c01686010bf2440413b8e810fa21f2435a947b0efa37742bb81d511961782217c3af0e6a0904303860b005a18042fc910104ee03dc175826700921bac210842f09361dfc2e08cb92f9e1f2224dc023075e1cd412086070c1600b430085f9220209dc1758049046e1f4c3e88e9d0dca1a3c34884d484ef00b42d085a70b523a7426c8e088483008c07b82eb075e099c0248237005a1f4c3e884210c021f3c21786070d32090435a947b0d1e0e5c35e86e50dda170448a9347093632ec65c824504ee00f465387871c05126e01182eb0d3203dc1d780490fa21f4c11b826704821ad4347947b0dca1cd424d8fa91dfa0ddc6f6449b89363c42120c02305d603dc1d78267046e1bac3e987d104821ac4466868e848303dc1758699075e1cd402486eb04823c1c7a38f950d8650041bc891512264d1c9cc87c9048a4ff40008e2709b6168426c4241805a10bc21080f707320bac34c83af0e6a099c02482410af6178c361940100aa24544898919268e4e641e7824327fa391c011823706f239ec6d28e2f1ade01f409881dd1f2e00aa120c02d085e108407b839905d61a641d780490e2209046139347149e245427394010eb11cd61338049075e0bac07b802d0c1618042fc86071d1a3c0c34c87b31e7e500448a9347270e37d4a3d8f790e6a54dc1208033007235846c8828b0a9a3b7c16c8f7284cf01241d782eb04ce3c7ca15802d1d1a1a6444b8f3e84cf01241d782eb01ee39d43d98f231c9a099c77e86c30d323514a0094571aa224544898de510324e6445142678d3255ec13388c71a8a3d3c4348848918f1a646ac8897a8022454434d3131c39099e1338e52909324549fc87af1ea5099e40b957b0d321f443618e6728020db448a891326264e6447e93fd0aee2124700877d05161abc13348499c0e206609881dd008e231a3d9d42b075d099e6fd87451bc501261d782eb04ce0bac1d787b328561bac02487370e8a3ddc2738ede8f6713fc288942b1e7615147a3875909ce1d1476c4267a856099a1d7c2eb0dd603dc01683af055d1e0e317894112964a7445787e50e7a193a35dc3d52e110ebe17586eb01ee00b41558e750c0217e43e783ae85d7397c35d82a505d51cd678183791ef115ee7a783791df90bae72f8e750d7603dc175828d0af61eec6b7457b9a9600b46a38d510fa61f442108429085e1d941bc83990af61ed46b9457b80461dfc1d583c9143615ea175ce5f0d7639d407b828d005a1cd474682eb0f061ecc74d42eb805a39e47408433085210bc289850d0a0244247428e892a5223dc35587b505d636cc19c8e9707923a7418a83ab14091ece0168e7900c23a0430586010bf2181ca488e850d561ecc880946b0f6a3a723d9c02d1cf23a04214842f0f6a0bac1e48e9d0756290a39ace5f0d7639d407b828d00661cd43c187b510d21ecc7bd8f1110323b2a3d9c0330f661ed4434842f08520f240168421073221247818eb706f20eac6534849805a10bc21083991c8e075c4248379126921a67868f791d8e3e8473f93bd27a1212676383792af6289475586ab05d51ece72d8e4700661ecc7a78eaf103354dc4348e7e8f6700cc0318e7b104e20949a393992a6e510c3da8fa08f07397c3dd8e748e6b1cd472d85011ca51cd672f86f50fa21b643e9890c8d83075cb9f46bb9cea03dc2148421093a18042fc87cf1006158c32c46b787b25bb22f1c02d0bc63a0474d837b1bb9178e9d6837906fe37922dfd75f17ed15ee3789484893700b474e83771c050ebe08e83570f6503de07b86ba8623018c28085e281ef0ebc188833b005a3ee407b8085055903de1888fb901ee23dc47f40f7862203dc24d82670ab6151439a84ff0e8a3db4133449b86220ebc07b8fb91cea1ef43db8d9f1b0a244c399849b1ae63b2ca1d81131ba9126e75f802d1b0a2454489934709363a24aa981191b25126e9cc87330676126c0898f6a893700b42d393c71cf20464aa98d88875f) (ReplayFast.packedGroup 6 0x11dc0108027036e25b40c290c2933b27644dd8631133a39624dec5df308126764dd849513b21f54239895910c626747188a1a933b254c42987d508e62674aeb89732c5a15cc4d1499d92b2218c4a981f10faa11741ad9797133926ee3ea8477139912563ea847508f211dc34486830cf64f6c38c84951376276c75d89bc892b1f5424a89d90c2a11d423c845d046a18c45018a0113ca27842238e5912a64a943ec962d1cc232ea501c6890cf61c6434187d527b6276423a8479156a28ec5018ebb8e22485a55ac1f10faa11d4239847908ba2ad42258a5f14320d6c734c937056e4e8a55ac6890cf61c6434187d527b611d42398ab50e22485c5024ab58c6207c43ea84751cd228424ecc3c10faa11d4239847908ee27fc55a89d914ba285c51c81f10c6e39a61ad84471e1d38c6aeb954312dd2676aa195d712d11f5620187d5084212721fac3f52af91f5620187d483c3006401381e102ed1f563ea849d0872113c2298e3113ca55f4252899d046e08ec11a88010ffa1ed44ff8a01079227a42358e618c5e1874755895311f639363f287390c9d38c638887d49bff040c19747d580361f5496e4961a35647c416b90468fab258422784030d1208dc11c82352afa12943ea87bb1bfe042c8989145221e447c8c7832f20c60de41848a0292c308dc11a840305511f563448dff046a40d48a284a5221e378c3dd89e506f2463a3a7c23904761144bfc97f7086d167e4b7815112c10f06acb82d394d20f04515874f0d1219ecac9871913e6188cb14844106861c448c982d3231e1f543de894d228a208c1ed826113290b4e3888e61046a443c1a1844106f20dcc75d849108c622c445282d301ca40d21e0c74f0cf60064013868d02ee3b1c3be8e4d0782268451781492d5a167c429959f1d8622cc5018a3b068209821e0c3c1029626c60a389b087830084013909b0eda39a43fd8907078206dc5288e3113a53b1e013874f003205dc7638a2b1356051c4c14ec78c3e58a4bb3909f21323b6476390949db308d4843861f0e9e08dc3e087bb0f6a422c954909b12f23b2c1bc83cd14353b2e11b8021004e08ec0dc96c703793b1e39e856321213aee2b18eba9d871fec1e04ebf8c4218f49934e538abe5042726c74f1c9a26223f9c6890d061fca1e0c021004e18f41e047f38fea394c3f94ebba982273275bc6212bb93abe88a914d13330ddc4cc4eab90a64a94b8c97129d4b0f547424e3d846e08eca104cbb8e2226723a7c4070e9e32ec1ab8a68955b101c698474f955a27346e487fb0c7a3a743a7856328091d3eacf86890d061cb4ae698230882121c33d868d0efa3a9424583d30e9e0f5471e8a0514a232ec391876d06a61c644f4871125051d3e1e9959f0032009c51d8a03014e32ec0f581ed06a606840bf89e514665304388874e9d4b22cc9528a9111c228aa74ec33b1d37101c65d4aad955a118c2208df9091e0f4c744c33b1977029cbef4aad916222cc9508e8914564a941ea971911c23a6c55687fb1976241c4d14aad936e36645564e9b87a63a5eb7a8183014e07aa744ce89046a441422088b3254a214c51588e1258626ac6cc8a909d1322c495083f31d12286c75c8a331d2718e4b084e8d8c3e58a2744c8b310a60fcc74492a508c6110411a8831258644543fd87c1221a5d9c39b91109d1322cc95288e11d1236644d54e8991624a844d88a510c463ae4553856328213a16a23970a9d0320e40f44e79a54a214c2238e789cfb117c2308a049cf35c6496191ae9cd326c46a28aac9bb31e1c6ec4e6788c611944ed4e5f846e08ec23e81b30f460f4272dc3f11f35395623d97389ca7120c3974e199c3223824ccc3791eb5167e11b8e4d1ca61fec4cc861b2ebe287c4df8a3b08c618dc6ac983d07a625e40c181871436167c51949999342269c4cc89b711c210ec1ed84630c321db4bf796ed306e0d044a089a3133a4cdc4cf4e53804e00640bb8a2b0eda19ec34685770efa42aa726c96f2ebe2582723c1490296268271eca7507aa297a71cc1a70b3d38be31a823704763ae410d95191435389e222975a9c332534411884c9c2718fcbc249799c260f5c1ea89789c2725bc1ec8a1e9c230064013823b046a0e641cb877902f1382634c956304d6245400095049c0f08dc11d87a30791380e1bb938703aa4d5a700c9db250e2ad26fdc8b10bce518a6fac9e512d2051c4ce4ded8c6218dc6924de5815a572a6f1cddf221e0b5c8984ddf85ba0b6c8814ddd8d1219ec38c4dd986b65e0244cc3d51131028e05182490551375619a8601065d368619a96d90209076e0ed906c9a6f34dc10d48d586be235200ec01d002636826e9c6191101372631e984e9b67120408182209b630cf44a14da58ff632ea6d0c63d0e6a03fc1114d9f8baa19326c9c0fb0045359e22986232b12359c2494d91a5565a243054d898c5a23fa6c2c4031e4135ce2b881ab0b891e963d487a5075d35be2ea8d949ad7185c6d04d678f2624d46ef4d63888257ec2474d618c5e184c40d88e08d670b0c19792db0d660be26aec3ff03cd356621f8e131b6d355642992a52e5d354609e8d4b90a641b26a4c5991ba616526a3d2a1250d35162328d4388765daa699c853254a41b496687d69a63029c0f64d2f88ca363265dc6232c7d329e17482f3086d2fdea9b875510ce24c43c74a4f8c76)))) (q (q (ReplayFast.packedGroup 6 0x36dc3bf83d3079121b6316895d0456070c3f989bf08c608749438065031a23da2cfc8570aee21b42cf87651eb623f465d486d846e0064013813d02ee4a241f987f310a238e44df92a1253a28cc23192871c5e36542d5847f1b8628ea2cfc85710da2144950859f108f397c2b492a90f4626fc2f988470b8921b642b8577087e4a2443688fd92ba08dc1158941254225440e183f30fe638e44df8a3308c618c410e928700ca063447e495192824a844a6896f1ade28cc72f89bf12a2071c94348578c2e10fc2438a1b08be215c3ea8e9d2d72123c9e68765116622dc09e8853254a22bc436d7610b3f167c519485788be185c21f8ab52e1220c4bb48765116622dc38480c310a622bc944813d0c4a5bc42628d55144a28cc2e98d948b3f36542e98ea31449125619d8490878f26ac1e38a2b004e00640bf975f092a167a3f9c23704765e1a2cfc6170b3e26249448e2710a6118c22f88fb13a629446b78e5f154d1256baf82370476101c24a971907aa217447d8a511c7235c455389d31b2a174c94393bf15011256baf843f046e08ec24a8df92e12274c6b88a50892b10fc11a8eab11650f1e16989ab14725d7c55542d393560f1c4e187f3090e0b4c708841908aa568c24382d3046a1fec24a886d10ae117c7338e5f14bd270e24383fd05a52686965834325811fce1e389ab090e0b4c1ff87f32cfa10642dd47f3846e0f1c24382d307fe38e44d5848705a618e43f989c3090e16ec20c8455092a215e11a886d10ad1fce3fd879b0fe525b6388919092d3118cc1b4951887e208c42c8df920da25940a389be878f592c1e3492d87c64d7a24ac23704720cec24a9767066121b630e97ef04c21d944598d5107390f1e1e38aa090af1874c1b88570b750f1e4d583c707a621b245ec5631d6d21b624382d3046a16ec22a88bd0eca0e7409e906d10a622cc4368260917b121c16985bb08aa1874bf7886d867600fa2ddc23b046a0e5e1cc8d4d072d0f1e4d585bb078d215e22a8a008b77121c16983ff087e08d44368e6710ae2ac44ed86350b7622f40c18d368b77121c16983ff0b7522f611a848705a60ffc21f82372d22600c3b28ab490db121c16983ff2b9a16ee341868d0f5a452c8a0848705a6008411a88571562169c98d913c878f121c1698683046e0084013868d047616ec3d683e71c2210641e382d50371215e232843f0c3a21b22ddc48705a60ff40138021090e0b4c2dd81bd135610fc11a8e1108aa215c52a8ab10c3a117c436cab52bb6356242bc85714be4b7c4ca485788ca10fc24688b1253a36d44f487578e2220c22ddc23707ce3b2c1e644c391624a8494e8a4685ab18f4b0842ad8c6234da0dbd4050c3e569a01fce9b12da08dc00c8027046a25440bb81b7222a449489c909f1bea167c01e82d705b215dc81c91930a9215348bc915d0d4a1e4401f84c31f9e453445e82a702161ccc8c5943b20d106de4b68951046e08d42dd82d5036e55f415683f1015625a20dbc9ff036d0b5616a91348b771eec3de957c85ab25b41fa8027003205dc844859f0aee37d47208235220638fc72189e10d460dfc2dd89a110da24b43b78ddd0eae116c8988de325ba0b546ad845d10ad25a61fa82d313c20d0c4b44a8990a615ca0dbc3f50faa009c00c8177004208d43e087bb224e125450181b721165024882914906fe25ba4ffc3f5004e00640bb86890d0608dc11a83a307e255f43dd87b51c7a0f3473084950e5a3b2c84491330b42449c8819135226e00f43638bf692a325b41fa86890cf608dc1fe8e112afa5f7c20c86f70e3227fc893913922621ed49ae871112a127fe344867b1c221c6421c841907ea1a0c11b8239092a0cbc198810b0e5621e41fa823515121fec4b489f19bc6377c81a496992d225444f889fe95130fd411a9039229a378c4a8496d92da279622b8d5292db25b41fa82d3153525b672389e10c2a279454489691d865e744a688233072118c230896d12c93b0e11a80e51bbf377c7614ebb88be11844e18a0314092a261ed86890cf608dc11a8719151255f415683f101563aec4f84ec3a05e0b6481849f193d227c4b8485df0aba60ca544c2350dee3b0c7639127220a0b644f885df15113b1e11a87c1222a44e48c282d90bbe27c2761d1930f8245124f2c9e51bba3aee3888343226125b6501896c9c33386420797629ce70d6cbb14e61846e08ec23f97409c8f0fd4723957d0f761ec489c914d092a38f43ea4e478f7a1efc11b8235055a391c08c918b22721d248bc4e478cf61a343be8577046a51cc2c991152072462c89c918522ba0b5c7394e318c624df265dc6152ad92ad6b5b848c92f307dc4bc4a479c8a5b8cb2149c388c6117c4e14a2f843a03c40914a03846e08e42408dfe93c310ec21e89e493b34a744ddc62f0fc923fe2ed88fe93631854b5c49798f9e121496e459f92f2167c4c449799c8e26c451749738aba2a6a3eac9790fa925464f6896907b227a23eaca1b147e0f6c4b94495892a27841a18a06892b0cfc1a089ec87eb08ec11a87d5083212541fc839912a20fd2052c9bb13b2029486749d9876a291c8e549bba3e6291c86b499d88961c442ae88e2892b27643ea847508e611e422e8495137607c4318899d1476280452f8a19088e0adc1ad880f10ba575c9be8994933b26ec24a87d5133a575c2398475140a) (q (ReplayFast.packedGroup 6 0x365e2a69190861300cc030803922d614746fd8d9720ce0c24aa58827104a4d1c399890b04d24644330854d2a4a40da6cbc03922d655a46cb91969c0f144c8c14dfba306144c6fd91769beb1a94703890b1c12464269dc0610a1e34ec3998df49c1315243c8c79122ed381e43783cf2a96380628691829bf700e48b5952906762834216c547023d00e621680391f9a233e2809182807310b401c88ce9bc71d1c3ec48cfa2ee13e48c1442d919e3f34216803922ed233e0198de30da201bc467919707721b544138825268e1ccc485826923220c14a274de380de462434c8dfb1c023f343a4899f1bc645da700d1891bf610b48bb8e012aa653544334dfb9bf64622700d1891bc637ee27f91829bc740dc0378de31f9a37d43998279021e419a6fac033104a022a6f1c6992996377e399810b2876419a6eec749231110b695e9067085a042c81b442d919e10b48cb4dcfa3361eec8ce442d8e92462436a87472322467437e87bb085a466c433954080731b4408c8113206e419c16b803910ed365e1dc93bd1ebd205e34b82a1052e0a2c8a5911322465f5c40b95612182364e84e8819122936160e981cd213a24d48604d738f2e0d9c1e54d718dea5c42002c7c7000a1f326a8c5692d29243611182210be62432653c017002606f2634c44b06864b043ec4ab188c660e46fd983695570d4caf94aa786920b0c6c14a818baa4daa42bc8570ae5297e232862f2ee129760a880f694ab10fc9bc4a51815207aa50dc63f1435291e220885d25424a9445888f92f3a123c3a3864e947710fc45888b32542214c94381c9040522d619e88b4919b17344664a39805a329a519c4751b09020e21d80829457113c70543c388460f0a512c06130cd287e1eb97489437069cbbc49a3867e268a50cc3f31c71285e3208d72940b0f9c6cb426583be0992500c4fb1c6510ce2128432920f1fec48349ff8e2a3bda4f6c523296527a6221979093c30b74b9247e1889a5cba18ac3150fc1097e117825e93b75a2496949d3867e5e2a4e1c33f2f1d089ea81822684fb11ec13e44d5869a13524dfc1f12df922d623088b4936f18ccad949a388965232347c3e70d1d267e01c9576918f190cbf242558d4e0952423c3ff2f511a461f99752886710cc34847eb916221323eac4790ffa0cda364d43f1b26534a192c3bd0671076e766864c80430c940ed80208b7b08e411d87cf08f210da0edc33b08a226da010c021064a29a419d82350472125c4db84550fe60d0419d89b708aa08d411c849705a626ac50b84c303b62812010c02114d20c9411b8f4b068e1f3cbb34021864a3a7401043c7a86a22ca010c239046a0cec24b89ab067608d421f8021078e37e4a2388b2878f280c4e6402186760f4c11a8239092e280c243823700320084013823b2afa5f7c05580490fd61f540bb8d831c7a4fec1e3810b0d921ec40dc859b0ad20bf42de85408fd70f4c22a8e108b77120c21b44c3887e3a9224bc4591e650dfe2618df8864b0cec1fa899e83c30c948cc841903c2125c4db83f483c3078420c8d5283c30c9420c89a70fd6465c23f8483046a444411b912108ba07848a383ab147e268c50282d30b760d0452e88470fe507863e087bd230e46548bf83fd046a444411b91210032009c3f9837f213207840bb8fcb038601840198517118d269e40183c1137e0b4c4d383fd0b7526fe1e0862309260ff41b68235222208dc890823b228e0e643dd87af230e45fc8cb83ab1c1213bc285947b22ad0c9619287ef2ecd26de11c82350a43039c17c4325864a08d488a8419047226dc16882f92ff215342a4915d22f214842829184936f08d488a91390d1219ec38c83f523260b644cfc03f13d90c963448683064a1cba4cac03918d24e4a185cf3720c24194185905e8e9f1d3c1fa434788ea0d1c3a7498d887e4f324c4c465301125f62328461143125be51f8467140d25964cf8723136d2576391969c92a31734bec48fd94223d5454d486daefa590a423c44d0c2a4f341bf96b88fe7125450f46718ed61da433842ad888226ac11a8eaa83b726ac24a8019004e076c0e183db028e05dc1f8908a83b7076c24a83c7135610fc11b8235108e0ab4733886d1c7225944ca8eab0c6222cc3f9486d9cce15a421f8019004e0f4c1f9848d156a05dc4b2899511621d9495485f31b9d0ab6709847f0306069c703896507a6118c156484783b608dc11d88470f3a11fcbda83f30791211e0ed89ab092a0b4c21f8e67108e26541f9886d1d12123a436c9db3022399c30b843f046a22c445988b72542214c95288af1c02087494492c30c9e060c078813d0ab63a02423c4951356076c7339811078e0b4c24382350fe622cc4299289027a211c1f988031cf11fcebab87e50c2e10fc246848f2e3223ec3a0864e83b712541e389ab0032009c3f9847d1cbe05dc2cf884703b61dfc436899508ca5d5c3c5486d9a8a15cc558885790a623ec6b741db846e08ec1e483d107a6060c6db89951562051c2ea81da908f185c45988b710a622bc2b98d5b131a030c3168d950c9e174c2ad971d12f9167e3ce8e60892b0f1c2bb82d31356121c11b823b046a28e442b859f11f223ec48092a1253a214c9528823251232ec09e8765108e28cc316886d12de603c4df847d11fa28ec3ce89790792116c1e98495288d23f611b823b2c2e) (ReplayFast.packedGroup 6 0x43040e680870d164d0a043c033011a021c8bb408d8062015c8c4806322d654f48918039226e018428e947b233600cc8c18513011a209c9a395370546452a031d1830a02018c268803304ca430449581cd09ae0232132c265224608dc01880572312460c280806300660154098829100fa452c01581d71cf6022c0578827104a466c4179347106e51ec293917704d6419c352830901f2198489b833f272509ae11b828d126a44dca9f903684cb460c280826522ee151c2a2903723221a7c16e8a0e84cb00cc36886a481171a8c0198e7b06f2556202bc08b22ee015c891826b0489022e02f84ef0062151c2a29183206e464404591131b76070c140408b80ae022c891405780be13bc01886c500ae09dc4138825268e4e6426282890a36151c2a2918322d640dc8c893fd0486430413291128513015c04280310512444c1c58aab1bb50a268bb808500ce1d0c193427780be13bc13b83b922250a060e690c10262015426285470a8624ec9c0427780be13bc51290370062015c1c5838923220a543a2913680af017c277914b05d6444c02b84ef04ee023a02bc6c500be13bc0188825079e1ccc48c946d298643048cd81311af64c1402b41119cfe460a045c26b226e04448b580630d86017c27780311cda39bc35c873f232e0a0481b802f0e8a022c8c883cf0c022464a61919b1af61d743ad854114721fc419587308503021402f86eb0a8e14ca135c11122d6460c2ac81d71a820a04889411180be146c8bb811105d909163a491368223017c28d91770e9244dca32811083bf0a14889405f80be0f4c375803128f61f2202fc03128f6466c34a914b00be444c11a95470aee0a5414d8283230644dc7e691230a2e558c39f8913122e24648cb873311d20f3ca1d8a2520ce40dcab489351b0a24ac2f0405fa2960914891828f1f9a00cc14491370a4a00c48c181df2182017c0e695710b7237ea0efc23700aa04c46f781df00fa0ef40de802b0c8209ac2c6942b0b8109ae02a8e5d270109168a58525006251ec8cd86951cd61b1401c913705423f3401980612306558c1358915122624649a38733079e21141228269011a0dcc1be8467056e0734a7e45258a4a448c01c913705423f3428b91828a4b0a3c7e685030a490bb639e9196806320cc89b82ed229626540189189106644dc176914b0646460c39b8fcd0a2e427434c86bf2952448a35fc833226e0bb42acc28922950c8e362828922450bb6467916b006246248c187371f9a145c4199137213a0bb488982eb2692380c89186bf0746465c191931685db00c48c491830e6e3f3428b8833226e427414091230d8a15641e78919286e4644176854522ee1cf49f99196919f42748c187371f9a00c48c4851700c6233c8a594a10d25233e0189189213a460c39b8fcd106644dc4678995852a444a467c1d31a811cde8c188cf22261cdc41991370062462484e828b0542448ca83914a921750ac89147378062462427f851122d645dc2a289ed23221cdc8cb48cf906621de14b9136906700c48c4803d0a8a382a292d42b22d500f63a291908063427401e90670a4a44dc419916b141a3f34018953d224600e4889934b00fe4304743829d229520ce2929137007a419c84e88cf22ee151c81b803710ee448c2a39037016215148c889f5106621bc1438243222521de2a390370da215148c882db10ed233e2929137119e0a4c8918039053e444a467c03d0a4a21d62ad81268d4b13f49da45258a4a0a947e64525a30600f4833909d010a017401881d305460a648a5911306ee021c8bb85130112209c9a382450d3e0c9e6cb8120810f419c02e8547206e021c4139347048621d2184c05d011220949cc93c9051a448a01ed09d007a01dc038807b00f243047e6916b224600c4292403da3064d2c01e916a847f0a6489b403d807a444c14f8fcd050e448c84e81d300621404a34403da13a0c24891828d226e0c9c8bb85472a5240dc8b582d7007a0a4c7e680630522452c13b823e864f42741849123051a460c89b832705263f32193c55b007a021428981d30252023c2a6882723224d1c4854309807244dc1528fcd064e45ac28e893f2a5245dc151914b1c0e0c22193c039226e0a947e6803d064e45dc2a390370d4a233c6dd88758a8a4642352c1d323050c9e01c9137054a3f3427e810d077234d481b8827232e4d1c193932d04864642345c039226e0a947e6803300ee01ec860916b0a4b1a2c8c14309807244dc1528fcd0066018413b808d104a4e642d093c7269645aa13bc1d7230504463a1919080cf03c401c8e6b00ce3f3428a873d04ed019e01c8111226d00e601c916b06123f34033915b141a462470583091f9a00e48b5806722b62834352406780ce21d48bb406780ce419c1848fcd007245ac3a091972ad214946ee487580ce419c1848fcd007245aca9486a593da462439f919680cf0c247e68041007245ac03a806722ee1d24a3e918880cf0c247e686a5206e019c01c916b13da465ca168875268e242c2a491908d4b1a9416b879181622652184c30922b6380469d91890612456c352803300c200e48b5899f206e37d483395290f2134ee184915b007245ac3a28d3b0e7e46441828f09232d0c26030803922d60c248c48e09285a50ec8cb90672ad2146c705c74922ed38260198875268e554c4858dfba06e))) (q (ReplayFast.packedGroup 6 0xc20bbc06308ba5d2a097c59f147d032622e806305a2008472180631356121c16886830cf61a3411d82350042511c8818e411166228c24889990fe501b60318239046a51e41fa406386ae29a4031806d019204bc54d4087a6fa4a8c942406380da018c0438a9a815f187479c408785a602bca69406380da121430a806302ee117c4f9871118d20f4c0438a4a82ef1854c1b89f280c725e421c848503ee1f3c19d86890d0619ec346823b06921164451872f092a5a840438e7d00c504be19d81d102ee26ac9828441025d074623189cc82ef185c21f833b091e22cc42982050186273476d86310ab6230c548833b279a04f44e68edb12e65c7453d40c99b4a0b4a057c115298101b65508a6908ca0324bb38237047201b4391898314220d2405789f3139a10f4c1c86b711623954525406d80da29a4550976702ee0f0422b89a7233105de232833b153618bc3f2895b10460982036caa114d20324bb382d300da119419d8a9b1356260c3178617087e54ac9bc81d5279901b63918a9b1356284421f80af00d903260648a6880db18bc232833b0456123c45888b312be26ac4e692a1253a214c30b93cd250e391472c806d040903260bb8aa1135610fc06484650676123c458929d069a23f20bbc0c91542119419d930508822a6c097c48f13e6044677d88b281930f04b2a82d2815f08dc11c81031d8102b615b831a811b117cc1b4087846e08ecaef406d825600dc01a40678e224a9a031c48f055a22ca030c35b101d017e2e6937880bb18546b14057839e072c7e2403d8f3200f2020c4410d6d00f631384db255100ee75082b0807304ac0328804806b0194058880c806300d4018915b00ae46242859182806b015c018803b00be14d401c91370062456c01d8fcd006a015c8c49183007a0c8c8a581d7022a419c02e80410dad00f601c9137007a0454833403da306015c8c4803122b600ec7e680350dce466c34b803d07be15dc177803b1f9a015c8c4803122b6017473b909d2a9a1b5c81b81c303ae0734026914b0606430201ec057231200c48ad8697260500e602b91890e7e465c01e8057006200ec02f85310072448c8ad8fcd006a4624784832d20ce552c020c6cb104d00e6018915b00ae462434b956300763f34018915b00ae46248c18039222608d4030891312321ccc1e7943b0dae28948338d85206d00ee02b91890062456c020912323065584033917700ae462402091230d8a018c89b803122b6244c0368ddf007640da033c06300ce44da020c0572312018c89b805f00821b0c8b585231c15010603191370062456c02b91890d2e010439f8749232e45dc4f6808700db00c48ad805723121a5c48a9313098215dc489939900be148c8c1916b0dce15f49fe919b213a43040ee8819026221c488940418062456c02081de80c7015c8c4803122b6205c8c1405f80c6015c8c4803122b6017c3748fcc80c700c48ad805723121a5ca0086ed22d6015c8c486c51215017e02b918900c645ac361805f224600c48ad8285051e444c8a5806d1b564d246c9406da18201b402b91890062398c8ad40639216017e031919100ae4624018915b00be444c14b913700ce45dc2a49037007622ec98989152ac2460a033c0571bb9018e02f911300ae46243a2887680bf015c8c4808d122a00c48ad86972ac5015e0318fcd00ae017c891406380c6452c033829d2225019e02b912300c6452c01c82a3226d018e02b91230062456c01a806300ce21ec1e7811080cf015c891803122b600d403380af1189019e033911300ae448c030803122b600d406486610d3a09a40569190819300c425f915a815f20ac08840ad860a015c8918299265a59c489b406780c6019c413808da62600c470e915a80cf015c891803122b6018c01a811080c700c4700915a80af00c48ad82931f9a3804018915b05263f3401a829122960a1c8898057104e4d1ca9b8dce80af015c84e803122b60a4c7e680350522452c1469137050e444c11b954b1412419c8608935071e40da02bc03122b60a4c7e680350522452c143911303a235fc43783cf2b02419c02b916b2a5245dc2848d8a80af13dc349403180ae3f34018918900c60a4c89140638062462402b8fcd00bf0a9414f91370072444a018c0312226015c7e6805f0a5245dc031916b011a244c9cc8a0120ce019c891828b0489023601891130d32017c2778063010f50048b5403180be015c7e68031010e466c2c98d7b072a4c14056817a810f017c277806322d61b0c8c180872182243c9fe408780ae3f3404382852245021e02b8fcd00be00c409881dd010e466c34a807309de018c439916a810f164c438406380ae3f34506851f00be462202bc0572312021c860806322d601fc9a540638062015c8c4806322260a748a58055010e4304143912300c208bc8c181d7046a04f473584ad0a0202348338935004640dc057802f011e202c36093b1104e20942d1882f0e6651241d383a5025e03240658449056e105a046c0632226015c8c482872246460c280829d2296075c11f83dd04f1021e02b91892306018c889829d2296021c8b5891d050e448a043c03100ae46240319113053a02140c181eb2306452c0eb86ab00aa14749a5953d28f6133c00f9123233615dc332836d1bb64c140bb406380ae46248c1806322d61474a9e91232a72) (q (ReplayFast.packedGroup 6 0x1562044c63308e202246c746899002567431e861d03de273c32d84b1095e18dc440885d08e226146c78a968d0718cc2ac465b8cb619ee2538a6a8ccb14ec0e8465b9002196a330d06d0c3a536a32dc6390956457432d85430cb91846253880114d5156625884ad0ab1182ea699569118d181e07d822b1c35179645396e88a4708bc01584cd0b2d129e01084a70a4605de2b180eb02ed148eb2585228bc7158c32e45238c42158c32c862b154626b40f784650c3a148a253c9850c42129c2b194110bc5129e16a85630c42504425389ce8bc7008453e85d7152d17866a9859f08ae28d22dec1c50b7316ac6e145b7ac962a8a253c4a7152d16c62d885dd0bae2aa22d8c98b0b9e263a0b3c441095e12c40f8888f12961f5c232888110ba22dc33686631b1e21340b394550edd168e4118db68b3f12ac25888e10eda4eaa2c9d40f0b861e7ca0b44db893616c2253c63509b6129cc07458d887e0f6ca4d8e228afb1c2454a40219d7e00822bdc4ab0962186c0a48dbf2d59008601089ce8abf0d7c1f28e5087bf13141ef87651ea2612c3848d3926fd156624d88df0b65152e3b287d90a831c247a84529904629b2010c55f00421972293c4b1095a1e1c2db41c583e212c425785f110ca086a044c85f103a136a010c7fb0a52200404487fb038a00844d6452581562022010c1f114d6149425784b11ba62a4c53584410a4e061c0108a968a4f118c2938d372542218c1ec83db116225642a0854b091d1496231885d1166086cbf681cf039612ac25685248043157c010454bac8612ac37b87410e7e157c262923a8a8328f44848a60838b07c425884af0c3a1134453888110a222c44a0885d20da5aac71187d726fa04f43b281c50a4e061c0e38df914e260fc5394527adea086c2318a76838b04f40e296f5147a383c53041c5895612b40e481c50a4b454c8b0851f1f89146e2d596528113157c9f3808914d5139e3ea8a968113022432e84ab095a45b428d915c82a71884993408988c607c43fd80890a52054a0b3c4630cda19a44a9885d1166370c10d946f1bf1054e55185230c22394a044c7fb09ce149454b84ef0c8e003c00385270c32179447388eb108220ac0a98089130a2a4c0b389ac811313bc255800b000e12b4847908d0a3e02247d545278c6a118c0f884b1095e22044a9885d043616acb0b8aa28a4b118c22081f1096212bc30e8a970c6a229c44088511162254c42e906d1bf2086c09e83d3030616ac0f39617132d147609e81ec89cf2614273851d0a4e26b431196551526149431586370a96196a292c61903e212ac25884af115228b446d85248a4f149c54b451d8a82118c30e851c8a971fec551451d895612b48b091530a3a146c8bd916f0e921d0c6b145418abe4f9c53545298c6e2a8a293c4ab095a45848a9851b2825148e25884af0be2223cafe882312b2098439d87e489cf2614273863503e212c425684af115220742d98183080e2942273c635096212b430896290aca02a432e86590bfa187430c85270b662394432852909ce148a294c471043e03c409080e51359149e0c1819303d60fcc3de89a5281a294a292c76d0b05148e557863b264d139e6cc89b889b712c425681870b65136632095e0863f09bc1f8847b2f6e0c7c19c44d788ca0adc21e871c89ab11ec137833106fe10ac1e99512898334ac5d7975f199912fe1a08eda893712bc2588880892b11ecb2e44178876051cb5781fe87eb113447143df8c4a3d6c95c813d129657aca3f43dd8bb6238402d894b0bda0f0645788fe877b1d444a7964287731104774956c876745041d690b8875f01ec49f43a7b0065a421d2c2ad29ba030212ac6f1048e4a4412a8d65058e1dcc0e8438f887a60d21c5c19f2d02078c07d80ff045d0e266de85db1bed0df62d585a721b50de61ad9626868f22dc45788b1253a119431786151c9a0172195c10306650c9e69e89488647247c490929d254a204218dd0db21c6169c86f403d8d5e1bfc0e84019803200f2184c0190d910c0e00c8934803b006400e409b8032026a177c01911950bb600c87a485d700646c842dd8032359a169c0191f490ab600c8f9c853700647cf40238032008a14ac01910d10a2600c87b2850300643d0427d80321e6213cc0190eb109de00c873484d7006435e426980321ad2132c0190a95089e00c8226820b0064082424580321a3a11fc0190c1508ee00c86068473006413e42378032178a11ac0190af508be00c84e68457006426d41e1803213620efc01909a9077600c849a83a300641d7402b803200aa0bbc6210cb217fc6cc80e5025f580445e40c98412082c20c85f3044901b60e481d5219d018e21d8988807f1e6c78a402788de4aba00dc5610251006600c8063260a006c01f8a688043188ca08401b80c64c141fa401980c600641fa806d08a20b4406197f90e12006c2de80211c861d3c1a381e119da259200cc9ab14d2006421f8063046a009c24788b3288e018c01f402780c60084168803e8033006403180271d76018c1fa80c9147e11a423589c7097229d2064ce7d12dd009e03183f50b3e018c0138e67140625f2013c063004d006603180c902ee0064013ca7508e211bc4e3976f140d00660bb80c9025e018c168845d003208e4013846708d211ac50389c714ea36840318237004244e488b87e90766) (ReplayFast.packedGroup 6 0xd0c1ea887e838b18542ed85d514e22aa40e289d52d0a294c22f9837260a27da0e2c615096212bc0f8863108c6229c0e288b1039e5fb205dcebd0c2a02ec22982e70bbe17541758aa30faa1ff44eb8e712b8e18c424d8a5710ba4df2173c453132e1f543fe898f1ce20b9cae3862d0936259c4ba885d1d710bae2d8858a8177185425884af0b12165c4cb897b0c86121405d82eb131e1164316896b306e1c4420995fc8b2f3af430a85df0baa162c321848505d6116405d8a73146a27ec1ed858f8e2231a205dc64301761e6c2b4860b0b81162e54680bb1565162675e8615096212bc2c489dd132e29dc51e81f10c62118c45387ea8b133af42c48615096212bc2c781f10c62229c24d88b110ba162c4bd898f250e3ae42d589750f3a00c22c7c9670baa275a2c5c5d514e628d41ed97ec8b13384c0c1861514d6273c23186310389147e22086151cca32ea255c9850baa139a184c485061106562c7892f0edd03662cf80c90c2a12ac2588d9901b22abca8185d9147a147c54640d99b32036430a84b1095e065498289f70b122aa431689371282229c20998368b131854710896913a9065630a84ab096217642e68195150e540c51a851f8eda23844a388db0b1204f42038652832b366406c85cd0bb2185433686691c421e6c01887891272520c0ca840d8c62273a0cac441038612ac25884ad095e002c4e59503138223844a088a71c9e392428f840c8017003c00584b1095e07c423188a7038a22c40ca83ad091903662c580d91c42165c31887d51391165e7108615096212bc3ea8a7113924c14a8181f113de2884453844b0eda25043eb40d98b1629dc557862901d64c3c2ec949901b22a340ab809b080a5964015458b82ce222428ccab30b9a2aba106c62d152d03262cf80c90419129e2ea8984841b2a5c2e985cd0baa146430a862f152e129c2ea80e50419129e25884af03e256d425345199aa6106407284c9131625fc26d85612dfe4dfa264ce1b01ca18a4264420d841a59944b344c981d6055c28c44a788e216f2106c9d70b9a27520b3ca730b9a29c2064c1670c5e185425884af01920834a26841908721d94b3e84a70fad03260b38a930192132226cc3d507711326a8184c8894f129c4a044c98c5e1854264894111c228b2264c4b1095e129e45381f1139d10860b295152c760ab40d2809303c9103625584b103e22704470876d128e236c2c4813d080e07b2064c0c92cfe058c0ab861082cf167c4c285df0bb62a4c313862f0c2a12c4257840d03e211c40b381c51102060c4a987e314d61dfc229930d0b8e29f49ef84e1055910363178615096212bc2068409082611ac45389410fae1d9421096d313951086b4280bb1489103620684a7139d10362b486270c5e185425884af084222c4459929d114e4a943f1840d0fae1dfc3b2859902e2273c2b486412eba10a4741823488433af430380bb144e213453140bb8c823af42b4862703ea136495484930b2e082c3ba8419084213242c58225017608d226cc6410ad2057c0b884291d0608d401584e109b110a632085690c4e07d411192ab123608d421494968c0f270442689c88b670adc013459f8b3e16cc04440c9834259f4b3f80c90846106407f84932f8e0ab22d9c6150c5e12c425785b28bc308d4bae45b7890a1eacac7459f935a16dc5518021153a181c30a85e1139e51042c181b104ca28b42cf8a928bc3275c2c185e11551129e32084a68cf715c40d5815d2839181e31886068cb7029c0f1461b8c22243228cc20f08321844110891b033a146413b461181fe03ec015460783e212bc258861529e5167e30c859e8bcb09dca2043a58b9e11f43138221255606a42ff82ad074a149a2e7c0ff2cf516de044862d096212bc30a85b39cae53ca2d8c643094d160e26d94d28ab318543264527845651ca28cc5ff0749136e07f8606894f114c23b82ea85bb13b48b64089953a00862db867b011212ac25885b10c6616cc0f7861b094e235c26d80210b9e1a0c16e85850b06060c3c3813d02a21d943c989c51c1e2702010c6330936237c33d80890042272c3c981830d06149c2e88a452b9a25fa26dc5b10c6602242d9861b03de126c42e84a710a2184433d802108e2363c26d897f1d725c3c5228fd3144d136e2d984710b6218cc044861b03de126c42e8d8f094e235c46881fd0ab219ec25584b1095a173c28c868305ba1614042818303261dfc09e84db080a078a2d9c9ad2c5a19ea2acc67b1002156c32e44db8cf602244b1897502a23c9c4b844a7896212bc31988a68113136c253808914ee3a3453844db81122a4c551863b2b550b7625884ad09b5022633d80891002156431e82dd2b3a26ca2acc5b1011215644008021096212b42f289cb13aa266c75e845309d62704ae38967138a175c0c4846b1bb2226c2d945e58bca196c2758a928cb702244d645e588e216c404485591002008425884ad130a2a4c4d68a7d030e114c2eb85b31d7a571c4728a2d149a22746ec45b18cb62a5a2acc65b0c6618dc4da82dd13ad022632d867b011218ac31995ab15510226044867b080a156440080210b6211c40f784b1095e1874440888f12a6252cb8d87e28b6307bc25884af1396001430e87650bc9156633d88011b91022633d81ef0cb600843448aa91506262c2d88633011227543c981830c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cb2c46ffa53a3d52376c3d71ce505f600f801302f91ba639891748dcf09bc1f79776895f12bc19746e593fe0742371c36500550f061e088b6830315b40c046d788f658c2365c6e50f591b2622097191bf1168e47d89012e32168a342c445040919de33b86848d8b1c24a6846c3a596316a1dec72307791b062318bfe8d7f131c2a940e988b203a235ec55b0aa91ae697388e08d6b214c94d46b38c622ffa160c2c10d3100e623284631819001e0038038806b001c01a4671800e19c2357c00711ed097e003825e8023001c00846a5800e205234ec00710091a6600388aa8d2f001c4694695800e240a349c46308c22f32347c44f2c551a3630c876d0fb514de29b85548d130524c1e468388963c4a336c61d1c45198e952979d0cc64e72334c44108c2122445998370e220adc47986638bd627a2303c55b07bd17c645785db0ca10e7e061813d0eca1c241cf45e187b23c922a5c54b0fad172e1ef8cf48b2f11e43fe963285d70f841754367a5b60be4359836714711626b73802a8af71d94ab645418ffa575a28cc47307d2172a1cbc455048e0d7c1cb44e788ca0d049478e58895f04dc257434786820d1c6e3432386461e0c3a644b1868211849bd44af80fa06f2256c44d07ea2624255c73b3001104e03280f30763214c1d8440d8eca15021d8c007089a18748368205025600dca9342ed88e207c4950929d07622292175c44f06be370406442dd86be0f8ca89420d8c3a21444a089871abd06060af96de82cf0d1c13040d9883253b2064c85d12a6370cb7a877f03063c9a044c4c72d05003e312829b099a51fa006c6e30b2d002e17685e0800f003455180c91526001c2bd8985001e38840054007800e29aa005c0d901920b74003800b0112185c0f784b1095e113410694f3114e059c42888f91282193c95c87d90302294c3a391b681b30834005800f0192190c044861703de12c425794f3256a0362064c2eb05ba003c0648e130366001c5358e0d1499032617581c30016022430b81ef096212bc10680c929e50836106808885d70bac044820d00161134044861703de12c425788a70b12214447c8941027a356c32792b90fb2030c204c55b0d110bae00782eb13090b7616e89850016022445b88af1ade2a5c334866d0112002c45b88af1ade003433184090aee22cc42986171c464a9495c876f124e24c43c4879b0061102616e88b310a6001c005844d081229c4b55897a88132a4c16e857b13090b76458800f090a002c044861703de12c425788a70c5a59f454b419588260742007c409139d001e255800b0112185c0f784b1095e001ca79862d001e374454b400f8112002c30b84b1095e07bc003840d29e5001e27387d5000e10244eb84e708f2190c11284ad0ffa0b743dc40078016139c25581c30112185c0f7866d001e001c2588663095e18b42e68589111e252c95c8765080a1ff43e687c730c60dec0ca815489cf0034255840913ba37440068ab30c0e002c044861703de12c4257858929e6223c09e85190ba6252c5468eef257112ae34184e709560222273c6830112002c30b84b1095e07bca79862d09cd126e053812288130224318800b0c2e07bc25884af081211342f8888f093621644a588fb257206045494409811218c4005861703de12c4257888f12961024b0c868c8813022431884088d1b002c226868d001607bc25784b10112185c318888f1296579a346c00b0112185c31884af096207bc2f88859040a030cc02849b11f6193c2ad93628d0700345514519801a1464044459f8ac22022204c13d0b11003600581ef095e12c404486170c5e223c4a58d5f0d061c2400680890c5e002c30b84b1095e5a2c47d864f0ab607bc447894b0b3e21644a987390fca590c204846b040a4ae40618181295e275495a8a528d070224317800b0c2e12c4257968b11f6193c2ad81ef111e252c2cf88590d06080c102813d01864ae43ec86898eca1c24abf4683889a002a337c2472a7500364c280890016185c25884af03de18bca7985df0bb6167c42c8e232d1623ec6b7800d0cde11c423586830d12275406c8a3114a606cc345c7a31e4d1a2600580890c2e167c42c8409040a030c101813d0c5e12c4257968b11f6193c2ad971c8d072a0c54389cb1aa22912337c4b1095e0224005968b12a618bc3f2861703de23ec327888f12961ce46af466b8ef25b4a006ca6b011218bc0058617096212bcb4588fb03de223c4a5859f10b222cc337866d000e19a4331866b087e119424692892ff6123c95c87d903020dec4c3800c8cc311447be4607811218b43178ab28b7b1de470745b186aa575a2cfc00b0112185c0f784b1095e18bc2f84597a63613b403d8d4e8b171e7c3ca81d08af7022400585db0af5162600581ef096212bc3304551869a5a6a253c43f032618d469b445388fe1e9c3fc44138ade4b221e3c5690c861712175c1a11c250b9e22c8eac84cb1584b8e41c58c8208d41144021878e2132005c021153a002c4d640d981b2176c0e240d99316175455440c9894e2a5a05dc4c50ac2612c2a8400b8b3e032406c80bb001609942ed85d5155e1f545544265932e262c3ea81c58b9a263a005c0bb0c2a19b433481c5132e25ec4c584410b9a263c3cd826512ce18c401887891096002a132c63f090a5a14b44897508be4c14132896b12e2) (ReplayFast.packedGroup 6 0x2c640a88b0094331b7ca158332942314d436c852e93eb1c8c597465f869e197a44bc72315f101862238060909304ac357478387a65fb2140c4570f9e121432189f528825a24a698f1d194e225c4248281059e1fdc3c18f1491a751042e794d303520ab446986108bd31854bce43018f3a3c5443c86e106be07dc23f87cf060106262ea862f08d61e1c0c485e91b1916d6317885110a6216494e88fb129a590cb8f864e831336d40c485b4915b11bcb9588ad0f021e1434b43a590a641b409e8e04847f173c1d280fb047e149c115841b01ba0ab413c95ec939318444e44a0d90c625643f34a098c5a367a503c343176127d622c80e313e9280e1378878940312142578d4e93f7118442649f79d7230ca128c25104d527d6a2094d3194e077410449f388a2574a4f7c45106aa127e3fe849e820b04146ea49ed923a21324eec5d503b5275e1c88d2893ab038c1a983e3048e4b547d182c50502025413a9606939f1e1c61a469786ba1a5a4e6c4551039272e4298d5a8b6b1e1c2da451986ae1462141cdb518e507ce081845126ce4dd40f992f125de18041418f6e9393088c4e3ca0b023d082e23e92ab044217cc105493b9b6a2e02105c5cf074a06a4156893b023e011c10549c5812e048a4c5c4711d9d213e3168d22886b11b4767420d916208344274245848a10d44c549c18aba19424b7c4630bc1071e21f86170c62118c4b7864d03b6071cbec49b987b2163a4dacc372d5a2d524d9c0ab025126b6142811e93571194c1c49a784de597c1e48183154a0f0a4d2c17102be267e07e810100550d9e23d81f508b20b0c071834906ce29fa4cdc3f1069a09bc05597328dc703f408086e293334a9449b8c40932f0f7467c499594da2d524c5c3e705a525be21f898b12de37e442881cf1a8d263e20c92ea93174a2421f896f03aa37e24c2ca6d16a5260e20d91a8804f0cfc0134981830660f24bfc46f2f7522ee45d864c9137137c44d497d8c5e300a4bdc3572b9d25e656685df178d22ee31885df117525d656f85df17f51dee226897484b31dec0ba825892eb111c5a0497386ae4a5a2e1c5c30b81071e0e38da8894f11a425340bb8c4a02ea20bc3db082d09561fe825492e34324863496f8c2e28ea1c8c3db1c310e161c883848dcf11ec373496b88aa5852056c33f0159259e2e68d8892cb1744775481188c620422cbc44f0b2d24b623d892c92c710fc742495f889a3aaa4a7c44d1aa924fe21f8ab4926b118c69b48c3889a230a497c4632fb10b4e22a82d2844f07d411342f1887e0bc2493d3ff12b52476230846508c62f421e3c615078d15ee2bd87c89237176cc204919818200aa48bd31111fd245630b843f03b523961ec88e49227051cc1e490f9202210e4118dc687a3060c50241b5908600420b7c1f508fe1eac31f956b0f9e0d7ca71816f02ba0c0421786e1036a0f42486c63117d5242e30a98369213115435a49038682123a47ec3d311ef0cec35a48eb88c20cf442748e9931a052468f48e796ce1aec5b248e5887e5c2246fc1491961235e21e8db08edf19042b484291d0603fc08785268cf7078496a44298c4e190421480dd1235186e320867b0c3603740688611046a088a30dc6410cf6234c30d82350c221dba469c45702de08223b7d2ab084a1dbc48d45f18be222da3bbd6a30eee0742468c44d0409233e3db9470878f11040ed41b383661eac1e346b5a54a579c35a48cb8e462a3a396c72314450be621782f88dfb1bf436a872c918f100415848c5858603b416188f104e209ac354877291774df466e48ab8f9e2602454c1cb21dd229e2f994388f5b513c3d648a38c7e55aa450d4d130911eb63d6872e8b8709fc2e1489f8db20ac244ec6df1b59226e2fa85f31b592226a9c85c0837f06fc7d58fbd03aa3f12440c5f30bfe155a43dc55b0f4d21de42e92a110a64a9447c889e90e753442e0487183f24d02434c247271e4b52432d0a323de071c86945318f6a14c242fc5f50f2a57442e0484ba7125c52422c7231805210698b87b50db656fc2e3464b8c2e176432548338a2e142c7f744d189a214ba417c44d12a622844ac482791fe4c446de48258bea3ad240ec35f07ce37021dfc3bf2861206614981ea902f507c9c048158ad2170403f94289023119422f8be6901b1c5c794480b88be118463948098eca3e6a402c13d2dc11fceb698d4d2dc11fc634e882c8b8b17142e081a526a51e7ebae827d8f3e09f22c9c1a10c82164a3f5c64f0fb723ec48088230d911ee63dc87db09ea385a3edd1630a1e3f023dcd14f22aa140c7df47b383f23a523d7c04b00aa07923b9c77301b600aa3d6c2c705fd16ee3e782c30b751df6339877d0f911e9e31897ca8f4b290ca158a188f43119447c8da712010b0618980b505811e6619d87090eca35a23cac5f52a350f461af83d08e2f1c5c38a81d08ee71dcc015478988ca21323c1c7af0f6e0e6a1c2c02d07091bce232846f30251bbe37786f303a10f760a583dc8b175a4c4ff427d8ad209f42c584cb30911dce21791a28edf17dc060456f8ade1d8a06bc0d70e6d1d760d38f8e81330fec1a28247013259aa35dc43b0d751cde0d287368eb70f6c2ed81da8eb31db44d843b987aa1db41dc474f8aba4dca3a6c1a52bd11cf62b486251af11cde0cd802a8e6b1384297471d8336055c0f3409b8056)) (q (ReplayFast.packedGroup 6 0x285c35f8d4f03620a6c2a984c7046a14f48d182cd0aaa226c39746bf8ac203fc308829b0d7d1f0e9a6866b102a4d4ca3846ff835253122dbc3e30b6d04ee5cf85cd1739037e37f87c30276373c5d183ff01be28fa6e7c4870c8e200caad493b92762e7a0f3c70914c5037e06980df04ee079c0f58093076d28fe1a98a3e91d31c8c8cc47c38dfe0d1c3e1930517451f0e1a386ff090e191c401873113fe23a43e18b2f1b8e22dc4578d6f1a4523a65978461068223a2162c2c52345203640681d08f8719043bc879f0ad219ac13e87c303624d0c2e04dc98ef236ee2b68161291136c631287e0957f18542e685d31586152c55f4da987fe029c95b46ff8dfe36a409dd2bf2c760374068813a9b5336ec62c8dbb1b5211042734223844605a46d84dbb888211846dd8ba31b7f185cc1b4dbb8c5e139a6d8c223034202740f246ff93ca118437f890b16b51bfe22086ff1b52364e2738c588dff11846d886ff1b2536c66d886ff91d61bfc4584db191d622dc4578d6f08c20cf44c681491b5b04f46918d8b1a3d36ae30b862f26d654ac4dd81d53031261e4c385e89b5318bc62c4da7a54a152a6d0c615306e30a26cfc6b512a50d8e1ff8779108e57643e687c706c65c1a47bc8fb11ee4de26cbc11111d5364e4858af29b23176c6484d8b8ef25b3252ac61714a931c663a866b18e12776316845f088218541ec89dc9b13501c0268047023d36165888b3b0f0e2cda54bcdb302062a5a4a2c0a71aca4cac07f819d128935fe22182b708da56a44d14d7b888611b415d4d7988c63a9a09bc26f08f60fc43ce97dd2f6e597c24a974104d603f408081370dea00ec0154d698c7e3e043cd8729102a0062543c63f1f021e6c1348a869acf18dc0c987872be9359620088c705521bd4bd94aa9a88a53b22c6c61d0b190cc621983308a47189429142b986ae0ae253bd44f0ce64bf24f0c47f0f3a0fcc4e9c1992e8d0ae615c8cfc86df13141b7937e85730ae4660483b88c64d6445888b325420874209821a8e3f118c338c61d306d0dc61f981e886df14ec2a996db01750ae61a982b906de0d341ed833b06e2132457f867115e10dc61b88c1f2af22d821b8c3db06e219c62309359138622ca1b8c2132f3e2bfca018a7686df0d3419d8c950cd2315a15cc33b06a60d3415c42bb856e1c441b8836f13c22aa215cd3b30876123c45992a511c2274c62b82b907b6270c64d8d9915fd0ae621d93b3091e22c495088b318ae60dc38888f30cd235942f38663142a328c5e7821b043a54ac15d82b900ca1c7c07c883b0ce1359621d93b3091e22cc95288e111624a84c1b86690bce2f3c64d821b1b32060c57f8e130106327a4e9c43b2766123c45997ad1aca5c645b089d316e535969d98c570eae19a45b949258e12512a214c4db08510dc6b1a8371124a0b7a332c55326c6132c3324d558cc622ca6a8d005203613d47fb4d37906634da6a6c41b294d005e00b80130381045608a94d29a83116c21b48339a8220cc5164d418a0a14442898ff29a7b45f47e481d3212d34ee03b93550c1934e6806924f09fe3ff269bcff1201534d603f81b8802b00546f940978142025c0154d3382624f0a66ec129024a02540844289834606640f0422586aa53da111d67f2a2a184209dc2770bea17cc1128223084603fc308828902750fbeb40819f0b9e0f941f74c6986ca056caf64bfbad8a36da5b2c29b15252a8e23e85cf04422a8c0924b418ac25f824bfc97f12a52c062ad8120956b029c95d4ab387e6517a557c0a702412aa619f9480954b15a46a44aa383520a6a525ca4b03a12a862b08f50953b02ac2b0812294771bc40e842cb82060d341378a3b2f6e0cac16592f6953702a42b08120952f065c54ac29b0cf52a3e3f18d210f0e338253bd55d151e4ad43158a7719292a3e59d8a8f15ba18ccac244538cfe114a549c5530aaa133429e802a952318dcb9d4a8f95fe139c59d4a8d814e0792543d6d30b892a0e31a8d2094fb03cc64a4a7b82b608bc14d91a294ef139c6924a7587b21d4a532ce3b058a0eda2c9c5932cfd25ae21583631ba90fbe07d80a7076e078a1c5c0a707de0e2a45cc44107aa198c532425f869a097a0acc3fb02b11f9e22c80e901c6082433d8157133d056604c815912d50c5e31b846f03261e1c3f393e112ae105418b475388ca22e2170c2e10ea608f4a4e4a738e460d0490d4a718dea092c1594a6387fe0d4c0538a6294d736cc0818197033a078433d4a61869209bca2e8aa707de2982534c47f2f05298e12a8e8e8dcf024c015425187e61e74b7280a7069a5edc137945d05521b9c24a80fd04a200aa530c10101fa028c015409986920b0c04c467b814e0d3408f43b782b205a4015437b830657c215fd83718ad026604c867a84bf0fbcb964233889a0d6c0a0876906f61dac40783b7057e097a118c231046622921aec44d08962ae2008c35d0021295e39184b693d327a44594a5386820cfc5734a4d83764362525c47b04de0fc411b9776948b11346994a43ab262b0251fc24725aa21a46a68fa29433286427248998f0e226226bc33d07aa0d6c26b4a0d9d721c8c5064a3d86924b6a51dc34d1b0528d61ea8aba94630f5425349a787e2269a516d23b24d214348064a278c6e139a512d33b282e5f4a50cc9051431288e398919913eb27d457c4a21957a) (q (ReplayFast.packedGroup 6 0x177c2ed881b038e2dc45a8cb6b0cd62dba40dcc8318fa19ac640461b8b6e071c5408a050c2a060c49745b78c622da430a85b7103a4e821e0c6310782206c5b487990bbe186c25a481b838e1f0c2318b510e2201723ccc61510361e62392c81d11f5186e3358c7c878318c430d81c70e4a0f045b7415d800a057475e8cbb1b223af42548cf313aa16da679c6310c9a23ec9528799088217a4a0589370e761d1cc008c20997712a45e28bd11796110448e81670bb63e120aecf4908ae07d400294ff1d7a05742548bc91b2218c432688f911f64a8495285b7140a538c43c818300fa4a1c2178799926e30522dbc6310c9a240441188fb254a610463785b708c611042f48cbb0f324de2540cb3f13a22d9a4ccc55b1b4d245e1a18ae08f870d0c5a8461b978a2bd4640861b0c62245a392ca6d16a1186e57a8c1519023cac5b445b794da304a186c615061912a63098c90804f540c5b64005800a009c63388ad18fd0c6642c894d126d0a061a886b48447253c47d403faa8e4e3a013c0271dc2088a013c03f1986088c0138661007e009c2db8c29265e3d52013c223007e009c228847706aa4f72013d62d1986009c07884a908de2c0c5bc8cbf0e46185c54040278c5e30a439182b7004d098e11f84db02be0884ae28120846b098c18c4223807e0014657403f8446376401f400d801a536478a403f844600143928597162e165c01f828119f62e2c6b7899911f500fe2cb861b007e1f0c53b823519e636b447d86511bbb15746784dad9716214c6d64d01988a3404afc92ca8f87190c3e781f7007e1e6c3e14dad9b7a33e2392c30112220d4c3924d6b98663cac6684afd9d6623fa57dc24f2fcd1b166ad8d5f01861b12392c24707fa0aac350932d04a9088e0028725115a088c67f4af78b9a33e2111c6471006088c6d4873119f633e439185cd24f92b0e2e986488e4b001439288ad13ca2e2a549c5cd158528a63358b948e4b001439288ad162d1c9600287250c5e22b4514882719f128a630b8f551aee157422689530ab6369c67848ad88ee25ca392ccff0c2e11dc22783f9093a0d5462c893712962084457906d1b7a28246d6460b90d6317a265c5d50b9a2cd2096c5d50ba60f7c593400f88de0adc224861703de36549b5972b048223e447d89010e4a1e1c38988a510a63784456812d04050016002800f18cd002e26684cb0015003e3058005001e16de2648b78801f001430585b71c425104a6980fb04ee065c24286432d12185c2308cbf068218b44c68a55300e04f42e6855b001e32f250bc12d0d2d233e07f80fb1d9208bc00786108c1728a42db80050c162c0c230861508822de49828583142e37cc1a093788c1728a42db8485000a2de498280e51c3618a4b428309122201540238053066e00fc53b823530d6155c3058115119e0aa2514c00514522c0c6e388b7115e35bc65f4a29800a2c0c00285b708c2261c1a0898d029232f24c3c6430f9e07dc2b4934d0a761e6c01f872f0dbe17022dbc005068e330a1d0c0ff2df5037e42992a5130d001606f89e5000a2db46ec822307de608c39884870c8e200c8cc8fb10c5a36a464885cd30a2295447d92a50e7617a2002c0df000a0e8223ec93716a10e864f28b6c835f152c5b5400581be16dc00281af15f611f451441af8c861de45498a0510f20f9c53486ff035e1b8414d872f07421c146ef8278952712d46b58a299b2a324a25acddd0ac212d457b8afc896b17545494005800a2bec25a847d945223ea002c779090e37dc1f386170c8e200c23e80050ab615847d69801191d37de6fb9289027a3a8c6b584b515f235bc549c5df191511f621f86171bba12d447d8853254a081406186ff15261bfc312847d0bd21c24a578b65035e08a2549c617087e12d447d8853040a030c952862501fe2a4c38485e895f72bec2ea85db193137766ee8afd07be2bde2e98af69bbb17542ef83df19152bee57d85cd15f916de06f8dfb0b6e1f3c32081f70f3600fc3e18ddd1453214c9448a2915f137eeb428dfb096a35ae48088231ad537ee6fb9289027a2be46c58d909bef214c6eec8b31ad72be44728c72896b35ac64b40df81be12d46ecd44129a603ec13b809d090a190cb4489c1876e587a25ac4b51bb227042208615260a11846ee8ac50c5a0d046e384b126f222cc2ad92a5157d377630a93051b8e22dc4578a09173d27066ec9305158207dc3e78643007e1e6c3e18dd90c2a4c1423083411b8e358c45b8709115e08d45ce8b950bb627026ecc0e71b9f0ff451f489b8bbe2702140c8d3050112d64f2889b1bb211841a0861508824d6445988b7254a22bc6ee8dcf096a18b46fad83716bd377630a8df30ab2193c2ad854b1bba2afc5624dd99136118430a861b306e2d6a6e7cdcf306e2ae26e7c5db306e2d7244dc4610c2e226c6f98dcf1bb137ce316983718a9373e3bc843f0c2e11842438dcf14a6358c4c6848f26f61c2409e88b30ab6601442997fd26c5373e30b84611b9e37746f7c56107bd373e2308dce9bbf18448d14ddd8baa177cc1b8c4e942f176c50b4dd9887e185c23084871bb2294cb5c898d26f215fcc1b8aec9bb3185c2308827142e373e1a08a54942f1754c1b8c5a9137185c32187cf08c207dc3cd803f0f860b3444d983715d5226e230814906822632166d83718a508d601f879b0ac2) (ReplayFast.packedGroup 6 0x172e56f8b4f0b9625d42ed866b1811172e2e58c090c4a253c4be93a08b9736f40a488270712215442c85ed0ab6236c4a68585126e357c25d8bc30e12545a2e1d3170b8516de48a83d311ed15e6226887685e318c43268901104623ac2368b5b05e231622aacacb0bb62ef20b7c16f03ce00145ff846d19f60d042aa857907fe2e7c21f898d091e04f445892a11d8a4a1a2bccb9f038e2caa2aac3411d7a540c68d85b71655153e054837a8a6f191c58d8f910bbe172a1c6c3ff014e298c6388e8f0db61c5a0b7c1e7000a05bc2aa8631068211841c6873d0a6e299c2108dc7068e230c5d145378c2a1cf43188ed513620174523855b0eca1c2494381830a9d0e362aa86470a6e200c398857914ce19ac51191852332177c1c64a67868e347a2bcc341068e0c342ed8b2e8a6f18c41a084611052299c07385371652021c0e38cdf13aa2e7229bc3410c6214dc6e3830d1186176c56045378c6207c41a084610c52371c1868ed513620174459855b0af21c2429b8dd294cf1854166983715d616de2ed830c8aab16dc30a855501ce10846e78b468e5b24dc59e45f1956e4b2c56545b78b6e0d1c60145b78682118441485b717fa2d1c4c6814915ad16de30a855508aa0d0423094ff027a17c42ad8ad717fa11046e3805d0bb622cc384937911b216dcc3545f195ae2ff42f88dc68aab1184c1b8bba82df00140f38beb0c6205bc2aa84210e7a33e45c58cff105e591a2aac5550cd6185439645558c2a15524c0c72310d91cb658b8cff19e2177c4654555962e33e467f85db0e5905be23686312d461e6c0b7951508420ffc39e8a6719f22e2c33785d919e21584054952305360dec96592b9188215fc4c0855486f725044a592a11042086c1bd906c82df1f7431888290c2a2d4422a8b1719f2209c2ed8b8b02de53fa414c63f0f36384c33585691b1620542e09329268620a25a8c631162e310467c8eff11fd295e388844b14ad212607382fc8cdf185c23686312fb23e4c326806501e623ec952866e8e9f1c7c41d466fa5960ec232dc55d17e905be58b984108ae33fc0b78cce8b6f17b4adb43c186820cfc5db4363830604f41e9865a83cf009c633401b8152006a0aec5d90c35009e0ae800503ce0d8c013844f07fe0f045e48d9b06aa2db435a885d1d2d0f0630a8027089e0ffc5e886312a062dd4b1c835501ce31ec35a846910ba23ec10e864f01e2156c092402787fe16dc3188027078219bc6d4884918350f061ff8631004e19bc238844d0c2a2d442da906d027a0f0432992a1182e23e43a74b5187fe18c401388490cdd23f632980a9027a26040f5484988e211343188615259616d44a0906d254204f41e0466f984226749658c8f129637c432945b787fe2ec45e8862f133a24dc5e3894b2a06194c4108de9167d11f62e685d919150d8e2cb81e782ba001442488fd18fe247433781e71b3616dc318844108aa1854323880316da11f41b18c9d147f059c25687e38e821d1c25b447d98fa1cf463a41e782ba001442488fd18fe247433785b703ce1f8c23e41e782ba212463f866f0882527c0f385e88fc71cf464e45b78fc6366c318844108aa18541ff8647100628fc5b685b7105e230c40e85cd091e23ec3278c7d16a2328263ec6910dee1e923f1cd9b18fa18c4220845507fe16dc41788c30bb25fb4247833b0d6a217494383ad0fc6323c05386f71d1d31f631884410c2a2dd45b3c7a1293e059c32787470bd119be47e800502ba212463f891d17a22d9c3378bca96cf18bc1ff8d9b167e23dc41785cd0bb21e2c5e68bc70efe545467948fd800a05744248bc918fe23f45b38c7d0cde31d263ec15d000a21245e48c7f16ce31f423ec4630c6218541ff8a47250e087475c818301e23264a62816d0ef223d423e81e898fb1e6c0ae800510922f2463f88fd18f92d9e6cd88fd07fe32ec51f48fd88c618c430a88fd140928fe51f8b669977366c231861507fe32ec6c885cd2fb536465b88a3f81ce28fa65dc79b197533cea9181e1147d32ee1d18c7d88c618c430a83ff148e4a1c0c185c7262e31c605396068aab59dc3ca85c70aaa137c38b4b6b88d218c430a864d2fb23e4c47d818f10a60ec40588d5a91ef110422a861511ee15625a8c7412c852a06231890a9093001442448fd8306291c10d4849979231fc2318615306e30622a7c3ff0f36171c3e496770f2a15542a7952f3041206e30b84630c6223e447d92a110a6206a3f8c7f11dc9206e943821d25125fec0a7814300691e6637887c88c37185449b855d2ba916de22a844108c618c430a864d2816245447e88fa896b0194424820288fb024c3b943c187ee3b1410d415d98ce00140ae8af90b2e2f24b1683c10baa176c23e8c99096a2dc223ec5db0bbe0fe4b16844f0c3611f41aa8b510d6a21740648e3118e111f62ed85df07f2113c2db8c7106be03249528dc108f9186e5ba8c9d0fe6323a2dbc5db0bbe38c442e8c910ef218944a796d316d50f061fc86150c6219341e088fb11f20fe4227847306be2074a768b74878318c430a864d11f6610422783c105022d9a1e0c6150c6261043268a8118264bcc47d415d95f200140ae83c10c36206c2db81c708c63dfc5ba45b78c621e6422a85b68c372f1459f8bd1123a10fc30b862f02ce36ac3a084ac878300140ae8bc90782115430d881b8baa)))) (q (q (ReplayFast.packedGroup 6 0x3b430a839b071b18bc1c68b3d104e2ef43bc86252da615a45228bb911f612be2ae864e871b18bc076838d0ef25b4c32d8928873703b430a85ca871b2d1c4138bfc86c32ea4b028b82868b18c41a288ff19f2071c5c18b5d0686021a1a2c8f911f624049508853104638c41a28a6d13690d166b58b7e86432044c1c42c98ac22712140c2c901fa14f406a80c084f7158404b81270252040414d42738ac24dfa12cc10112d508a631686b2838b0c8413d858882eb11946d54161ae0a23ea076c36d00be0d341fe80ec825b18bc42740ed86da017c076812d02061de4240864702ea09cc0b08d4f095e3c740e287f71f1235c413541c589021de40818175038a372401541c59c2a379c57d826b0fd24f5a0b0c4810ef2040c0ba8273025a3c5c401816108560d841c6832f045209c42ff802b053603020b0c4810ef2040c0ba8273025a07140b0839d073610741978335050e0d120e2c103038a385412c41c5890207dc45f839b07320e14164802b012a0712139c10306be1bfcb6e8259850200aa0bac625099a05d412c86b504e616742b58dd4825b04b40d54345a9c21f12139c4cd02ea54bcb7841c59bce071439542278ffa1a3a0e2c2730de20ac20d8c4fd24a904162fa95f681db181c076836d00be12047c487f704d61bd432197372882089c2f840ed8c0e39d4515836d00be06c424081f7058611541a2824701da23c4a128f31020a3dba0d8c647020614b41a68b41227246147c881b1304e0d0c57741b18c8e3e4426585cd0baa119440641ab82061204b5e81b103560714140c29b05011b2e199832f0daa10ca35ac42b083a5bda357c6cb0f95181e1b6805f09720db402f86471e2e200a2f8c3fd09423aa402393808b0f112430b82028aab282c7d144af88560d7c50043f9824e152408f438d885612ba005c56903ee1894455853b0015094e1a482c308aa094a006c07f00190a0616491a2825b15a4b79405f800a079c0b7805f0502165c1fc862d071a11cc1af962d0c2a15542bb86af08da17c4316864f0ab61934227812d01922074560412d825a2b222aac6150aaa113c2c380c911962074549458793262b24265866e8aab18b456f8ab715b220bcad6438d8c0e18541c686af0b0e15542e98def164e581458446af8c2a2b7c55b8d770ab615741ef8ad48c0f3af430a838d871a259c2e688f90b0e4a74ad68ade8be323e447d92a129da214c10d8ed713262b240c8818d0d5d0e361c68ad88b0f11b4316864d2fb223e40c9929d2b5a2c4a140c16f03ce1cf402f800503ce05bc1fc85970c2a282447d92a50baa113c2c388cb126e2f0c7588281169d161e2ea86151412232c47d8c0911b24a944358937169e2f0ca4380ef027a161c3b2835110d116de49b8bbc8a3724dc5da439f88c20cf4475851b28b5017e0b781e7000a17c41cf8b170c0e16dc02f468b8dee0aca2dbc1f108c218b41a0830d0b9a18542208dc7148e3b544598ed70436156c42992a51bc212d455f405f88c218b455b861500be10fc6e385b7096222cc2e9855b254a152c56a4607962e3af402f86070b9a2ca2303c3410619017e230862d0c2a2b641a0844100bd0e7e1cf8615121e28221cfd3050c2a10d45048b4311f6113442992a5040608143ec839f0fad17c60b7862d03ce001435a868b14a6181c2308441091e22c445992a1254a17c40f88ed704361184220848f116e22bc4b388b310a61854c1b8de1096a2ae2303c62d0b42191c55e8ad312ee2b9c4ce866f12522c543038f908d17185421a868a8d6b1ad439e8a530d6a11b431685a10f3223dc75e880c91ef1734186480d92162bb23ccc64715ce185449b894b1d7a22bc7c8864c8e7b185421a46b58d6a2b4c6cb8aca8d6b1854345c3c1141223ec48092a510464d6449b8bb68aab2b245068aba871b2c34b028b3482df079c0b781c9071a0d54227962d0b2e2e7c1fc8d231b3e3d521c6c00503ce05bc0e48bff071a315422783f90c2e108622482b708da07c496589411292252c452888710420d644d1960b04050fde31883e19dfe19321c6d62d173d078e093812501260a6a0e4c16f039210840f387d50e7a078a13ecb63133a2e6a0f1d6a3071a0fdc0f1861508da09f41f087232c8e5a744a9818310a637a46ae43e18c62316468f815d11fa344a13ecba314ae2d6a0f1d51502ca58ec06880dd055a1cdc04981e2839305bc21081e72c5a1f5439883e103920d5407389ff0aaa0fe4b51877904fa1e6440645558c62155422783f90d1515562ed855515811a2e5ce8d1f0d6a254cb2341c98c2a07242b486250d162b044ba8a4512a51a2e23686310bbe23dc10d937d0cd6060c3458cd6839318c40e48ac11652155641789748393185423686310bb615545ce8d1f043611340e489b18b6a080a47bc5df10ba18542aa85690c4a2914514455590c6256442e88532c8e23da1f0c6150c62193447c88fb253a0f842aa984112e90f86227847306be0f84a768dc1174525d67aa8b2e91ef347c5d18f2b18b11556524866f170110860b781e7000a10842aa4877813a1b9a210c4210e7a1f5443b96a3071b0d541c64877908a25f4601846f1376254c9528b47105e357c3888bbc8bdb0c0c0f5455582de079c00287d52c5a18541fc85cb11963d546bb8953254a24dc2aa866b0cb51556227855506aa1ad455b85db1691) (q (ReplayFast.packedGroup 6 0xd741b6808d004e11b40b7862d0192178434d85d304b205b43bc86b508821a5c0c1821b254222c448146b59d4630fa12cc5cd0c5a168407c8259186d1a6e236862d2fb219340c98901108630ca2f0d6bb01910d761b6808d02de009c0648da908da16841ae85e10d351ace1b6808d004e11b40b7862d01920d8434b818304364a8443188b112b223ac7aa8b928c0f181c668435d8b420d7413e469b919630f225ac44d096902360648da901191a5e05396988c1725044a592a11042182a347c55d1729083630a84630c62083425a8d468c17086c25ad2a103e2087411884b4811b0324a81808c8c0f11a4b02819312a234122f0d605032609f4bec437ba5423ae4667435d8b9a581461b427d98be173463140f99886173462240c58c2e118c31883433072263445888b32542214c943821d3036019409580c7018a055407c8837107d0236046827d09962eea13ec27d0c62023430a80c906ba2d8c9708b570882059c16e8b550f42527c6f1864e86bb09f4318808d0c2a0c141b680c9038611342f0835d06f628fc62f45f18fc6059a1bdc463089a18c430a882f118617642a797ed091e23ec1e9864f0e8e1d046af87e506f602a462845e1889a09f4318808d0c2a0c1406492e1189227ac62185b50b3a15e4102814f028616b22dec9f7188909f60468b5b011a1854182836d0192070c13e835d18a603241ff8463089a18c42bc88c30b9a1764943848f0306153c47d864f0c0e313c3a380a906f6357a2a7c44d10a64a94ade820286bb118c226863103e2193420597d911f6214c6f0881b096909f604680c925c23102046c4cb04fa0d7406492e117d618541f080c90c5a2ffc2de808d17c10fde2b08088802318c432688fb11f207c4bec8f931bc22294032801086bb09f4190c61507ed09f6265827d168e09f426580c906ba0c842db8c09129a4b8441189ab17d90c86265827d06ba03242e692e1064260445f788c3007260e2190c0c925c2132c2de897d11860c845f5435d97fa03241ff85cd0bb22ffc2dd8bf484fb03242a7827d0c2a4b844b4835d1725153e2f0861512d217c213ec5e104fa1c7c67c427d81920ffc2e685d904fa16f438f8cfa84fb18c4965871f04fa33c4234854e8c0f0ffc3cd8f810b76171c39484e903d517c606483ff19f217342ec8cf10b7633ea2f0d2e10191172e408848e8b7b1e8c3ae45bbad461e6c7c0810704d516b6b7a80351c8916266ca896716b915ae973981c8a6f064c49a45298c6225f2265c0c907a336cc0ce8a9687270e4ca1e4259948e3ae2129c7cf0906509422a834901ce094c20f85ba84a71154161834901ce0a0412982ff2f12096401540c986da017c06482c306920e6e07392d4871b2b6c2e98ad4816f07c432688f9254223ec238936b1b1a3914b7a8de10df61b1c3c085ad0d3253cc05b883c868b1b1c95292b90eaa4a942268d5f25723784452869b0df61a5a064c9e5019109f649b894d0a52333a076c47108d22c4a064c27d0c2a03240768ad7068a2af44b48ab8868b2bac38f8b1684fb0324076827d04520d1430a838d07a20e6c5ab8b5f08c6291cc0743d18c2a0db402f80ed0452071c1e88c4518921754c208a0318650f4630a89371252252c2ad88af141214dc326438d8c2a11c44c5838d1bea2e3a1c6c6151316071c2ce8d01188a04f43bc899d1d4633d21a2c36d00be03b4064827d045218541a2856b177e2edc5e189dd14062ed21a2c6150c5e15ac5df8bb7167a175422084ad02ce1d1c120427d819209f43188615068a0e341cd8b5716c6110423185e1148e4a1c1e88b54873724dc4a6882314da2e2a1c6c63101da071c413838d189220a4621438d904e24dc4a5882120da04f46c58cf8868b09f431880c906da017c238834506ba2d5c22085e105ba2d521aec61508e260dc5c543458c620db402f81c70b3a209c09e8d8b068a310c23d835f07ce602c49b427d81da09f41cd8829168e2eec49b894b17fa2084795427d81da18541c640c98b2e09f457580ed15ae2cbc1b6805f08ea0d7449b8941254a0324585834f2da109f622784cb04fa16242e585bd18c62d8c2ea8d6f0c2a610447d881d187916f63bc861513162d7c2ce813d0b7a3a8c61c89bd189d172e31886150b96262c3058b628b972d7c4138c5a8b1309f42c48615126e252c4578a091a45162613e84cb06da017c2c4965b08e218c41b6805f08ea185449b899d08963b3c4a0834f2da22e146f78cd88b130db402f8475069e162477d80c88b1311c430a8ecf126e112c388894104825b442ed8ce484fb132c318827d0b122d8c30a882718be1de431296d30ad2291490093a08b130db402f965b0b121de4b698d8b027a18542ce8b55137a2d622cec615089a26c22c4c6150b122d7448d8b548b1318c44138c37030a38c4301969d10ba1ce4c29427d89960db402f85890b3a18c42e587792da6362c13e813d0c2e161c4288853254223ec45d45cb8c6224dc4a0894b254222bc71888ff19d116261b6805f2cb618c42c487792da6362c09e8615133a112c2da82031729162649b844b0e22250412092a10bb638c466f44cb889e03b430a85890996172c5df8b3d0e4a28222e5d8110c2a15aa2cec7a3125916260768615099660442b58bbf176a06245e1456b926e24a44ce894b0ab622bc47f8a09180a2d2c1ef8bf88997) (ReplayFast.packedGroup 6 0x26da1f0c4670c5a10ec1ea83e103b6174c2738c5087c310ec233862d067a09ec1f085d31a250f8652a8ba2859f016c1068c7300b6083400284c9059e185c5ba8b690f860e7e21d827a859f016c1068005099231fc167836118410b3ec1183d5059e174c5b6976906c2030c05d8c8e859f608c221862d03b5083617b8db3050217f40ce81970a45016e264805a83c7117c6544067af562e02031cb931b6a2dfa02dc05b1da2016c0318e211a36019c031805b19f218b425c8005088a185ca6980fb288209dc04e8e21001a3244258855b0aba3434263852e80cf2e74031c05b09720014baf805b00c6184ca6980fb288209dc04e8197090a190cb4484b9000a388414d81e280c7016c7108b9f00b6534ca20819703061214a0184b90f9e07dc007896711f223746c3877f1e2a0b3c33f836b1a81016e0cf806700c608341cf820d0c2e016a1cfc39f19f2001468f83e107aa337a1f0d67d08460684b3f86171ab204f4b26835903c90e7e0028cf903de0e7c6948ce518b6135c64c439f9a3e337c1b0cdb5251a1aea106c0671739018e033800f1532029c6d981031f0e04b40c1819d032e0d8430b8063069e32f4093811f0ab6030c32793110d09018e0078617025a0a6c090811f0ab60cec32788f912024a74411820d087e26240318cc6841b34141068cd080c71aec0318ce886c32dec5d48b83174a0d6c3c393e32bea0f5412e8b8d069e3592033c3d1000a5d7c0334359813a1842033c0671ba20f44002835916e22dd42e68d6080cf0f440339685173e259c4808b5b10462db44758b8a80cf0f44033800486bb040c54a4329801e2de213dc3d50ea503de0078cbe80cf2d6c03380ad91de22ca033c44317162db45c0833d07aa250a02dcdd1025a019c194805b1a3e03dc056419f833e2ad207bcdd1001e39644a992a50d86174c49b8dd1189a101432980a90ac25f0c0f58089032e05fa056cd1f1ba204b407b968101e239644ab888d015a314a07bcd1f1ba204b40078e590d9a25640538357115e19246b289450ab64c5c37885331a19016e0338329000a37440a8805b025a1ae472c405b80b61734691405b80b6159c6914067865200146e8847700ce190ca6994412d1203ec13b809d192209ec1fb847c80cf0ca46488329000a05446e88c9700ce0fac0cf80f714a211f207bcc9301ee0012033c12d04f6173463b8fb100ce238213dc15101ee324a0f1c27b11c2252c457835d07ee078a1aec55b06ae04a21acc32917463d544a992a506b224dc5ae435997463d544a992a511c20012194c0a71b66040c1a78323833a065c14d811e85e33424175c5cd01ed09f633f832884f718b45cf425986821f0a106cdb519f5078e32493730b9a2e5a0aec34d0655028607085610142048207cc5df0ba62c6a05bc62d02b90236140827a80cf11aca8740278896019a008c28103c6040414d961b0055003e30a800f06da02340b78005004e02dc00880f90b9a09641b6808d02de03e42e98011004e02dc0078005019205b43bc820d1d462fa212ccbed041b1184c1b40f980220db40468027016e003c0b7862d000a1934480882311d62faa008c0b7001e0db4046816f000a009c06485971b5200442e68c090b6e0cfc388872308de112c19140b7801e0db4046816f0c5a001401380c9016e165c5db844101f22ef40b68779096215747518bb881f3003c1b6808d000a02dc2cb8bb70882009c230816f0c5a17341e09378816f003c1b6808d000a2f0c007836d011a05bc0028027019236a45de85cd1195003e0649503001d004631683e0801f18541b6808d004e11b4064816f0c5a03e400782590b9a004405b86970306086c77d885c816f60dc5c6401186da02340b785cd004e0324316844d08da070c30592ca801f0324b5d80f906da0234013846d02de18b406481c304fa003c1d180110ba6173405b844b17160cf46ba839f1ac65ae42ad8ba9081a2e6a05bc36d011a05bc2e685d3004e0adc236862d0192070c226860b25721f643b287130e1a0834226836d011a009c23681f102de18b406480b719f21a5c0c1821b282a60f442e87850f02378450b880e816f34147a68cf6802318b43268901104623ac0088b930896090438980b6802318b432688fb254a214c47c846d2fb206347c980f3056e113446884b5018e4ae43b38010801f0db4046816f004e03e413e800f0b9a03241ff85a10386191c40186b3089a0bac0b687790f8e1f34378973d29110bae303820d91d64b5c106400f88da18b4bec864d0326240441188eb19aa003c5bf427d84fa113c4bd427d86da02340b782590b9a113c07c80c907fe009c13e953b108e08f41ac82b708da07c422588a51106268a13ec44f08420d8212cc36d011a05bc316864d11f63bec07cc36d011a009c23680c902de18b42d0825904fa28143ce81832fb2086c2e992a111620bac07c8441120503e61ff80f91f1a30fa175c879089e1ff424f828d102509f612c836d011a009c0b7862d0b420bac17885d301920ffc323880306ba110413e8779259e0d1c628427d89ce09f21aec0f9187e1de4b4742f184b20bac1b6808d004e03241ff816f0c5a193417888fb11f20d7c5ab8c4901b3036440e42eb86be0db406483ff011a05bc2d0844f108e0d742c4896704fa0bac5ae435d88e6113c1af88f911f653b440e8b6284b3))) (q (ReplayFast.packedGroup 6 0x25044a3813d03d6237446d8585030612ec26888cc8bd7019402d800f0b5a02dc2df8ed10b7116fe2df8b448bc3054417545b9b022186a05bcbdb17b202dc5ea45ad880a194c05497c303d604c40e0459b88e23e4c2d58e28812718bc0494531834e2ad2270c45f306112d60c18a8c878318542f841db9426259a049c46503b501960328d990126185402d890d1aa6107470d815701d603940078cf917d632bc470894112964a84457864d0c9e17642ad8cf109c202a407884b50431024e0328d53083a10e470d815701d603946cc862900b60f0431884630c2a14c4078899f043a1e9c950855b1162123c19d801b0252024cb0181088a63468c270802b0ab6024c9bd833b023d0f0602d80651b32185470d815701d603942cd83c1001e2ff45eb876d0a625ae22cdc99f0cf513868d186e7024106d64228bc882ab3414baf8cb481bf11c42368c8680cb05540da80df09c2185c03280f1001e32bcbaf8cf90b3e1e9c2cd846908da30cc1288c148b3f156c1ef8ddc8b37037c02d890d125115de0f3970f190105560da80df00b62434270861700ca03c40078caf2ebe15dc2ad81551bb915de49487a708e231220dac0df036913b6098817e80230d34a2e801089c3037c5c544b583065eba088c0a72f5d037e25a806501e2003c088863108c6087442e92a111621384231843f01be123a270c6c9185109962e981da84bf066463440df8c2e037a088c4b500b62eec088861704bd044602d8bbb04ca0444007805b17ae1aec1288be084cb016c4be800f17ae185c27088b3116e214c45792892ff65c3c327813d01862ff4132865a89c30d0c2769719092112d627084b48aa323845c144e18c6201940788463043a218c4ac92a11162003c4c2843b0d76123c12c84e114da09445aa44e188c6123c12c833b170213845368b6289c3590c38d84d487a3029c2a8415587be33e2056cbd717fe1aec3d28be080cb0194620815500ca02b41e8863109c104ae31886170c9a232c09544e19bde138225fc037028212fc4a044e19bba24a2095c8f925425bd447d88530c2e11242c3981b018e04ac25fd2a103e211f623882310b5910861f981a303d10f460328b8a836b016c5f5415580b601945f540c5929e22ca032c0c502aa0194056842108fa15dc2cd84bf189631540548561098a14bc3e785690c7e5b840da84e102b607ee0fd83d0897f185c318855d097e193c3ed81e68b37174c2cd4577887e18c46c98c1888fb055438f8420818b0554056847d03860c1406285770b3737bc625457789ae185c318855d0fd5127e2ae8c4a818b185c23186310aee03141a18a6d1db6263445888b30ab6157409e814d02824a844299287043a5fec06180352e3a29e223ec15508432a045ad41b5815213142b096e10a5e1384117415582aa06d430b805b1776097e02d8531306d06d602d8b3d167e23ac24f88b282ab02b402d84b50b1236fc0aa81b504be102e2b48a8684bf08a44ce41b580b637bc5fa415588ca016c6014065815a06d412f85770c2a18c40e1840b125e193403288fb1202214c4118a6d02aa10ec210940b25125fec1a0814d028202c44ef87f084bf016c0da83c1015a185402d847d0876097c4808eff104629645d8425f80b612d432686510cb614c41148805131906d6056859b0c2a15dc318864d1202208c47d885308c65f640c1840b038629b40aa84210d764a24bfd814d01623b94416800704be279a0aac065001e26144f192892ff600dc0958155016206d22cdc0ad00b6166c32d8def0969166e32888fb254a24dc2c4c05b177502b6056858919f1165e950929d0b725bd22c4c0ad1716003c29bd75f195d135e0078c2886c70f5429b40ad89ae02b41b185892ebe314a2c4c4d7015a10fc30b8a6d068622cc76d88530ab608140618aae86c7003c38f8c28865310fc30b88f911f62404950885310464a1c10183631bf102b65ad84d7173a0ca40568a6c8a6311845e444ed916660e42328c0289af016c26b847c87830f0450344d780b612d4263d75f17f912d602d8b46893f4a94396447d801e2f5a210c4630c6210eca05864d2fb2076c480818307aa208c12c825f132904d60bf81f902690fde1f996e508f6274c015426987ee09a478a43f784d234fa1f5d4d1263d0f46312860f0a7a148a1c5c35b07aa4f8a099d72902664c7a167c4ed0a61018e0b584cd0b35016e031944129a603ec13b809d090a190cb44805b080e0a52031c2cf00b60f44031820d1a4611bc7d889bb12a63bec62a42cf80b6083403183d1192508361068561059d018e02d838b00c630d402d838b07c2335c054859e87c318b42e9861a80c7016c264800f07a20e2c002844707c20fac30a8db512a64a9495c87d90eca1c24550806307ee103620280a706ae4e5c6b243f7880a1f24378835712890fae31685a10c2a24ec4a98959254a22bc3ec87d70e121d94550868f126e2b0c5ac43e180b60e2c67183e107a200141f58c5908ce0d6c0f784471cd10fae2648ba287c30f4464b42cfacfa59fc21188ce841b15a42c9406380b60834398800509920b3c031827b0c2e2e0213dc62d19c60fdc66b406387c217ac30b827b1726018c4bf8b5684f7119c1ad843b07aa0d0413d89431b9a2d8a1f0c62d07c20fac6248c3f07ef174c36643eb87d6174c67843eb856e110c67f87231eea) (q (ReplayFast.packedGroup 6 0x191c02d836d0036012409a812d1006099463f8cff009a01740fe805b06da012409a861719e208343664265825a013402d873100ba185c0cf982304ca46647d68fb10ba609ec1ea891484cb608c02e812d088a185c64984d718f6323c1ea826489af0d8463944d19792139c601435995ee33ea09ac5932cfe04d42b88358892f118425544678de6321c2338cd4841b33c42e98cfa826b164cb3e967f0c82083424b85f50c0a15c420c842501fe04d40f097a0895b2424a6444ab888a23ecbaa8900893f1c8c63f449783420792206c2770c190fae1a0883a87cb1fa42e243c1943a2dac65243bd8c5e185c78542d387ca0b4a031d42b0f71017602e962d009a01741de836d080a11441aa92e30a82018c1e08615088e0fac39184b70e12039ca8543eb86aa15045d143c186aa18545a7877b01ce3d54a8594b912a5018e0318b6c877b2de4026805d06aa04ee2288405093a108caeb80a71c3e1eec7474063809a3d1402ec04d260a2e2c02e80630c2a0ef409d83c10ab6118c21d8b6d0d1e0d046e396b911661db4952854b17390f06231863108760db402697cd1aea12c432780f10676240452388c91046086c38488e7080e060cba889e10f3a59d43b943bd809a0d24231863101ce0ef42ad868f0152291c51743bd8276120c02682c30692118c318843b2f9a193c07888f911f6240419792a1254a208c10d8df90d76060c1e98aa70aa2029c1a3c27114f607a20fdc55b0a9504ee04c8ba280c7017409d819b168e534ca208485280603ec0cb8277013a03fc02681e103ee0db402c8062833707ec5b6413b809a29ac5a3405d80ba2de204cc4410c2a18c40b383c10956238a02ec19b0132079c0e4834108c63b542ad868f0c2a0174b5c830d0e121d947a8813a83f70d1c5d14099809a07ec3e78483284a02620fdc04d0692091430a863117462e042208b668337013402d8b4682670d4c24b40678f9e18fc2b48e13033606940fd852280c70134982805b14d6019a02cc16b099a018c02c83eb026628e2033cb6d0682019c5ce43798c3a153a190c62516c90b9630c8378859f10ec2704137869a04da162c3fb18e1037e23180de839316840e4422588a20892117c6311521080e3188a828333079c636407f85a201fa0b7c1c30191017e1b6805e82b70db40b740db81b60b120a1c32d118904ae30b84ac819f0d0433440cd8be6217a032c0cf0006033202dca6b000901360328405009a016c318812b00fe37bc30b800f09ae050c47d849f0c9d016e02d807f1775050e3128853254a29140a1895e825701fc032804d09d62d6a05bc93705ca04aa03fc065009a02dc054840503d6194c0ad8561098a0dbc297807f0535050e6ed86c4816f01947688065016e18c4026805b001e0d5c0538143087204445568183027a066430b820310a2214c95088fb0432193c07888748333013403280a70802003c1ab8d65022201f414a8aad00b6050c20e80b709d62e5411782b30dd61bc4140932b0a6213ac2ae8199059e0cfc1de42cf87c22dc2117cddb00d60a1ca4587b8833304440c18aad014e18c449b83e112822eb49508ab3171211a410f80f114f502de05b8ed100c902de032800f045e100405381eb0ca6566c05b81991bb60b3c035422f814e01942008357009a13ac02d800f016e0444556807d027a08bc19082b30de20a0499589370a62252cc088821133a161c5a24321955a029c05b840100d60a04206406b850e01aa0a7d2ef04b5050e97d959b06ae1004053897b1aca0444556807d02d6056c0e0932b108219cc33c404d8286013462941438642013426881432ebe2d6a0a1c00f16a6003c4f18065028630c43ea87fd185a575c2e6834f0cde079a0a1c631105e15e422686130b3a39642da8e452dea050c0a780351ab512fe22284be89a301342c444bf8c2605440b044438886410c16d8dd6888746f44d7920a863317b40f640b786ae3592026c0652c5a02dc268804d0ace019420287d50c2a2e742218653027a0c642c344bb82222ab40c1813d3079110e22184bb1a2e1c4449b859d14ae12fc67644bb8c62267205bc0b7009a159c032800f080a161405484ba8b0b1764baf8b9489a3016c5fe805b0ace02dc2ec85bf01520134032800f080a12ee32984bb033605fc029819986ae1a2a026c4d10ace110c05b806500b6003c09d975f0c2a18c40268199133a34520ccc5d31a1901360548631080a16b432981eb027a060c0cc817f009a080c4288853254223ec10c864f01e22c02268c0651da2016c2b380b7126e252c4108941253a01942688c051812174cad68db50b7e2f2c4cd8be289a360442c285d90b9a56842df80c309a116165a585cd1691159e032805b001e2f5c5bc84050c6224dc4ce894b1042161c09e8653196d0b962cb8940816f019405b87d505c9058631881610c990b9603280b70c2a159c1ab80a70222060c0cd81a50536047c07882e48acf02dc30a806500b60d5c05381110336069414d897d0252156c78244bb880a07aa190d62d00c902de032962d0642019476880b70bd60194202861500b6003cc0884bb0b7e194c054813d03d606640bf804d126e25044a5929d115e134432482eb0ab630240948e59069e2f2a268cc0d003639641a78bcc8977016c2dc40b780ca101430a805b001e2f6c5ec80b70ace24dc32985610152) (ReplayFast.packedGroup 6 0x6411586df2fc653fa1f0cee1132e0862006c62901ca00d40fa836d1dc2191c1f08643090a160c17b944129a65a249828f911c36003409893eb037a4d6c023805300ba114c53b85750d7e61acb4981150e5e110cb2287b9187d0dbe2b0836e87c33b841f08cfb1dc200d458b8615141223e447d92a1254a0fdc49b8ee1176e04dc2de43f78c2a282447d92a5126e2edc21a8c1487c33b8467d8ee101ca111c22c82190c2a282447d92a50fb21c2451e8beb086a31fa1efcb81173e18fcbbc418184e614f40c043c1809a2b2a0d9c1b319210606b7084c50302025c39a822a86cf0b9c4d28366801707dc31f87cf269a002cc25931f027a1d9428f43bd826e2b921a5c34b07d258bcae7438b958a0f7c5924387809a2baa1bdc04d15f10de60268ad686e318b43178b388653214c34241b980e606e217dc4772add0bae1a689a684f75c0cc14415b8836605a00bc01709d90556510813511bd052e99e90cd00f6088209ac14702962e32060c3cd1ae60f2c2fc841b08560e1c17d40b587b611841e3405b869204d201ec035007a00142658b02807b00d4013803d0b06016c70d403d804e12e413d803d0bc2016601a8b28807b189401e8027090a190c3e785a1006a2c5c02c96c1004d01664ed853b0ffa3c6201ec027097200d401e85e1158100f601a827b1652111c30a862d006a2be40608dc70ab6157402c88b2804f00d401e962d162e00f470d813d05d600d40138b29007a00de1408d5301ca38542934027807a386c09e82eb1aa61064982962d0b4200d40ad81550ab615841108183004e2bb411f8036804f18541f083431f5a009a02cd2a50a962c8201ec0b506da00d413d85e10652040c17b8db30bfa17cc10c834f00b236241b8803d15d60de4585403d8c2a00d459a8af307c200f21bcd679126d00f66a496df0eca2ba42b5803c86e3016401a825f06b2158457683e116450d6602c834f05ee17fc2f98db30502173cae781a904f2107414d84cd09664bfc2ab4329816a09ec0f784470c2a00d458b8b2f15f225d44a992a5126e1f64575870908a20d54b1c80e705fe2c2c15a972684f700d456040b58c5a00d45608b2f016a04ac0b3c74102cd098e5608b2f08ca5d5c7aa8af884bf040c1a78aa284af158429242399aa6106470d80e504c5086601a8b16839300d457c400f801e2c0a0adcd53083a106470d813d01ca168401a82eb02aa468c11081211416011c13c415589b62ca20a8c43b09cd030624b864e816b297c597407f806a2b5a02ec64314d1016e09e82eb1651016625c81f2807b2c246da8b26806f2bcc5778ae707162b9201ac0a700ba00d4026800706aa1144202849d084a039c17f845d0c2e0fe409480f110f500d6026800706aa1144202849d084a039c17f870908ba150497d92e300ba357c4a0929d036a26ec6014007806a013401b8349000e017402c80e7007a02a42b0812301e2016c129853719f1016e67f86311c8a15e467c403d809a00dc1a48281006a001c02c863100ba185c03f8ddd0c9e23ec42992a5007a094c678944725d64ae4aa3841b05e61d943628dc500b602d43258379078102d631886170c9e23ec95292b910a641b422688f903de29bc6588cd106ea11a4301818f114a1e9c05a83b080b70fcc3ce83f70ec6095c11c403d8c62185c32788fb007a52d40aa403d858618c430b864f077a263c47d4037806a001c02c863100ba185c01b864d19f20d64baf81c90a6d00de22681ef11f223ec42992a50aee41b495c846d19f215fc118866e806b013402c8625000e18c402e8617007a23e401b803506f500f600380590c62017430b803c806b189407388f911f64a8442992a5148a41b430286c5027a13340538034807b167c327403791f6253c67d403584be0dc42108183005610bc10c80f10181000e1d897fb000600d2003c05908c618c402e8617009a039c003805b0ab6291c1a484630c620874078849a800f0164231805d087e18c430b81ef00fe001c03f805d00b2013401b855b01ce118c21f8631007a056c054812301e2087442e92a110a622c4944848f068205420adc27b02b6079a01ec05900fe017402680370ab6039c106803d04f718c41a0855d14f220ea106c55b07be4eea01bc463087e18c430b81ef006d056ebaf8c9082a3079c0a88c90800f0cec4c6848f116222cc9508853250e087400397fa806f5f3432788f911f64a8442992872ff64a24003c0b1006e3b944168de1000d00f6054803c80b718c402e86170652193a01ec4c5017609cc2a98a110ee200f202cc05b00b102b63918cfe80b70d4c0264059809a01645358beb009a0164535805d015a2ff4baf805a815b013402e8a6b0c2e37bc32d8135116623ec327862d0a52094c05641358c4a0a0442992a525d6511c522856d0d8a38549a7405b82b22f5a02cc13500b22fac02e805b0c5a08a40ad8067098e2f5a02dc04d00ba10fc5e4846100b6196c1068bd706820ffc256420daebe37bc5fe405b887e185c2584059809a07dc02d94d328823884242940306da03ec07f819704ee078404e820d00b233e4baf805c841b0274094855b009a016c1b681f700ba185c02c820d08c212ac327862d04cb5d7c68d420d8c2e083447d84ab10a6117cb878c74841b193c3168c92826b04d45f581350a52017421f84d0826b0134073805d03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x11b430a80cf02a21134005898b031a016c65f87f3196e177c0b0936b0c9a6104b958f93027e23e447d83130689016e0678151001618c40c68615038e113423681f10ae6051c428983d02c24a8494e81850bbe3914b218def19ae0c4c02d8cf0831b00d402f8228801700d402f803516065d7c5948625089a1854003897512a635dc00585b5254a156c3f081fd0c2a00d46bb855d0715054630a80cf0366262c01a805f031a07ec0a88b79197e06040ed4151819e06cc0c681fb0c2a111c0a88f551aee1a3c4cc895282a318544c58631006a017cb168151030202646ee8d7682a3054467d418d8c2a06320fdcb9d2c5a026467c41b38c6200d402f8ac12c5a06cc58b40cf8c2a18c401a805f000e033c22680f3104e08b42b9814710a621640b088fb129a177c3278d1303f6347a067c007019e2e8a116c007198508a630b8229045a063465e422d8ae6214494e964684533d545818b292d625c3a0f1c615031a2e720edccb71eaa177c2ae982c82a3054465f41d988761d6a0d9c151160506362ed88ca822b58b410c40cfac5a00d402f8007019e045405a80f31986001c4f688b7115e050c0c0889b1a25060607285610301050e0038d22822b00d402f8007018a03cc6618631000e27b445b88af11fe347a079c03501b7001c59740cf800e03146618035000e020c59740c5ac5a02d60038cfe811f2b640ed8ace80b70fb402d4065800e300a02dc4731551010e0038c96801f001c5d1400b8c2a262c0ed844708da18c40f88e590e46295c6bb88cb12a625544ac929d2d3a12dc2ae85ab0b5216949528de1032206342cd870f0e161d0c44787d701e614e441e8769076220ac41a86a511821a6403284bd11da0c3c407808f06ea0dcc02140079dc2002c00380c8801b0b0c1a4848302060cbc6a7952d07860f149eb82690e2e0312005c0b50016016c00681e31b41003600680b50016036c30a805b006a003c06781032d6603dc50488fb254a24dc61440cf8c2a2f5c2319837019d016e006800b01b6185405a80e7069204540818b7900b6157454e8cb680b7002c241810300420b0c1a4832f04de016c3168ca9197e0f640d5824912c5016e08183490586120c197800b0882008413783890c9e23ec48088232b1a016c6554115806a002c06d80b516062f5c0e38b7881b7003400580db09722f5a06dc00b260a02d42318da0819f2b8c0e38b52816b002c7708cae801b002c01a805f000a2f5c006800b03ce00d402f8021038e002c5bc83410016185418684350bb632fc00c8cbc804300d4581400d80163b8401a805f195d002e005800d016a008430b8f3907b6389c207977b0ae621644a68d5f05b2051c42a889307061da4351822d10a622cc35d81c710ae1f7439d87450e161d1c71a85df019e040c6a7818303b200cc507939310ce21bc4988695079e1e3474886d2819f04dc5f040b5801600841ee800d0c2e389c2308857016a202c0d98c92816b003400580210c2e389c23081c7179100360108ee106da002c2b980cf07ba33e43128859129a357c3848dc5028e3d6c3b288570386003405a8cfb154a1e7a067c0210016215c77080cf132e261c67d40cf87c202d6010800b0ae6214c47d88570c2e3b844868cfb0c9e1fcc6ee400b816a0a040678229001a036c08a8b9f00420f6c2b4800a822b033c05a80db04d208a401083db0c2a163c081800d1412277447d92a50bd21c245ad80c51701036e01083dd001a2e7205ac00d0042033c1ee8b9d130e2e7c1148021001a18b42ea80b516d9033e067800d168d033e0068229087600841ed83dd173a18c4041896f126a060c1ef40c581b6353c07383a1035209e419084cd022a5bc402982fc8043008425c8142804300841668143007a033cbaf8b290c4a2be41a09359018a2caa166cee1000d08a6770800d1715050e01a8ad70c2a008431880cf2ebe1f6c327855d024700d45948def1641033e01a800d1581025e38f83ea80433b8410c400d801a185404b83dd0042190c2c182f7260a324423082cc8043003404b83db01ca008400c8229019e048c0a1836f1a1e177c36083c6824708a41ed861501ca10ec349884d078e22cc2ef92a50fae1d9405d8d0e819f008400c8229001a025c1ed8615010603bc2ea89dd141202d447d8901254a208c28d8491026e281a010c09707ba00340678bfd012e0f74006862901ca346c3cd83db0c2a10ec31884631bf224d401088b703061c2445796770d7a193a067c3dd07b6185404180ef0841025e01a800d1dc2025c321858305ee4c141bd846114a61d644064097806a033c04b80191655025e06786150c52039401a800d0f9e0e04140928b06f22cac31884630c7e1e6c7c0880d0e5223843b6894112965ae495088af0676086c769864f030603c42ad96770b8e048c3d9809709d10e0656b861508c62ca43b696b906822be2067c615001a10ec3168381019e050c1bc846306c660dc01a83bc8287120c314845905ce0d2416189a5065e050cb0740cf801a10ec982837906f607c42318341070e0aec067438183b618a401a800d15b24a2c1fb40ef8c2a18b421d83db0baa2824a4380ef078e23ec480813d081e2244952882307021f64248823d0e120cec17e44218b1e2ef21fbc04d0106118c406400d801a0f8400cc79b0c7e07d43e78569269a170429d853d102a) (q (ReplayFast.packedGroup 6 0x193447d805f254a18942b481510fad058600583c71685050e00583c7171d023e005808f157904b6317800b16fe1194047c08f078d03ce0058b9e80870014003800f0c2e010c2b9885311f6193431582f70a51010e01b8035000a001c56f80270a5a2ce201bc029006e1854079804301e611c431880350016001455d86150c9a4dac7c9844711f21e8438d80f105da2af415a95b081e718c40f88005060a185c22281610c9a05340a088f911f601341944043801661045c040378c6200a401a800b000e00dc30b8445097e0584326814711f62cd40218625129e2ce201bc007159227445c44029806a00141828007005218bc01b81ef0c2e111432688f911f6214c2b9868530525c3c0a68141009a03cc08a80270a5a0d645984115800a090438480c506f103ce002830503de185c22288f911f6214c3429829029a05040268573006a001c07780271dce168c58d40ef8b462b4a026d2a108f900de0148005000e00dc02682cb0c5e002c00280cf8c2a111c120864d0e1223ec952872d018b039c34340b5806a002c0028007156e009c2968ac4809b001401b834f005218bc1f6972111f2156201bc005001602d401b8ee7173d00de0328029001600dc3c488b1168e4a743c5877f000a18bc950804c816b001400382cb016a002c5a340b580ca002c0418b8a80cb00d405a4029800a001c0078617088a00a406786250c2e00d4002800700862ce4773852904461932021c617006a00140038d95007a23ec56f8853254a1f6c3428d5f25962c7c06187090d0e2bca014c00f088a185c01a8005000e00a406281471c6a05842ad806504be3b9c4eb8042819f15cc0a3885302c223ec32680cf1dce300a067c0070259031601a8007166a2ce425f8ee715bd02d60058ac08127002c5c0400f8016003a047c3db146900de0058b8a8053001c42b85e11669002e00580370009002e014800b02de023cb16800b02de00a498290930c2a02d400280c50c5e1194697936b01264de43bf871b07a60f6419d8495306e308a05ad62d01690316014800b02de08b205ac00b02de00a4657408f8bb632f2032c00707ba3022014c005006e00a4032800b000a023c3178789116e22bc47f80b50a5a2ff205ac065011e18bc00583db087654ac38d848702de001c0e180050c8e200c05a8481020608846a98e1b229a04c420e817d064a06f205ac00b011e18bc0328789116e22bc47f88b3254a00a460280ef0b6d023e005806507b6001c04793050c2a163c62f408f87ba002a014c065013200a4005806507b610ec3188935030625bc04180070286338c0c080e50c521e8ca3b942b1a9a083a014c06500160f6c21d8df911624a7431880292c2e1dfca95871b08c622dc45788ff2f9203c44b78005063e337a014c00b0c6201941ed843b1bf222dc45788ff126a060c4b78083000e001467480291a5101960328447018a002c31780b50bbe0394067808f06de33c2047c0e5000a0a04314834905ce023c4d2822b0e120b246ee88e2819f265c00540b5818a111c30a862f000a193412088fb0e124a943eb8765016a039405d8ddd011e24a462040b58e12002c1ee80050e220394621808f88b228f2032ca330009013623d82ea8087001c68282f11969002e00280350086002c56b852d1655010e0798629006a0324b168005007a002c5678ad306c2119430a808f15a260dc1b383c0801703cc04c8114800b010c31780cf009a002c00280650c2e15cc42988fb11fe193c1068c9080cb019405a41518eca3522032d62d019e0134005800502a2010c317806508760f6c2328789116622dc42992a5115e15cc47f8b6f0c2a0f1c32785df0ab606ba0a8c007019e013400580050c8e1cc40a880430c5e200c8cc8fb118fe10a42328c91095207620a8c0cf009a002c002862d0baa010c63f83db08ca0f1a067c04d039102d60268b6c80cb013463f4043809a010a02fc8fb1202214c41185730f120f745c6404d809a017c005800500ca033c05a862f1eaa254c4ac92a5115e1854327855b0d1e111c2a540cf800e1cc402681c300be002c002836d02f6078c0a3872321310196b168064816b11bc2b988510e462762032c0070e62017c323880311d101360058005088e185402f8065009a02d43178f551582254c4ac8853254a22bc34298290fae1f6432780c3027a102205ac04d00be002c0028f5512a64a944708b28809b013405a8661001502d600380650016001410c803504c50196b16805f006a4c14032407f885208e2032cf55162e294c493405f80ca017c005800501e60f7400381c306da347c312807f001e051c7ad876502862a9417d407f80160014079805f000e215c5d1406580be002c00280f30c2a001c05a84611c4e066a02fd62d00be185400380f30016001405a89fb116e22bc50484291a45017e005800501e60f7402dc0071a3d002e00380350016016c0f38bd1159a18bc03f8b3f0c2e15cc42988fb11fe19345e58def12f1016e005803500be2f5c03f806500b611bc0058007036a26ec4a98a89168d01fe005803500be2f5cb16806500b618bc0058007088e2fac1ed81b52a550196005807e80b70194005c00b03ce033c2388615088e0724767805b02a2051c0b08c930bbe1fcc644415180162db400580cf2c5a026463f405b8392079c1ee8c90801718c40f8803500be) (ReplayFast.packedGroup 6 0x372c53892a525d6511c95c82f31c2a09243b28dc50502074411d8369005504ae0968011014604ac002844117562d345c3863506c504ae00280170256120c0518011025a3cf4bd682b901ea0b0c0a083d307aa029c5f28ceb04065d7cb8c8ce710ba3b5c10d80f103060d1c1974141800a5eb479e80f5000a5eb416880b3180103d60028f3d01ea0f545f2871f187503d60028757178202ce30e8441273e5da449f8831116222cc3b4876b0e16222c118885320da05040a68375114a02cc065882d0d3a201c34a80f506821c8411a412b800a00445d080050022028c09582d1025a3cf4bd682b9028a080c0a183d52f3e296c1f54143800a080c220939f116208c41f58143193d0516002861d1e7a11045e78be51b8e0f541ad84c309b222c44599769047a2254ad280b304f604f40a684b5046504b60028011025a3302095c00527665eb40958b4d16e62d8412c871101e60adc1c789e911e504ae00293b30c3a60dc5e08c61183e27f4095412d802e09440028017014600440968ba1000a0b449d9847f0f3a0fcc1d184412f5a1f7415c861d028a0d046e38d632d7222c445987090e161c3c3b4823110a65c646ad906d23e6030c0a0814d06ea229415a82bd05fe032c20d882d079224c434e869526321e3426991ec828b00149d983f3179e327c50a86352ebe326c0a1971910ba029c76b821b01e2060c1e583cd03d210ac13a8a7a8287001431a8441126a4e7c0c888b111660ec49508a7d1dad04b60028ba1022b00149d9861d057d028e00b8011000a510425c94d301f61034a0189110572045420380a2822b0014a2084b929a603ec206809d032e500c488848503ee1f3c15c845b04fa1a84b5082b081f3001461d878718c103de0028c0b181e56b45e74017800a004440180f701f2045400b8ccc822b0014be081152eae00d41178a8f000a34b45188cee822b00145d58baf169a22645c340f9800a0ae46608005100603e45d080052f821874c1b8a61007903e600297c12e9e1cc490d834116e6328c07c8bce81ef001415c8115000a03da08acdb30206029c19140f7ae9e555200ec0051741005e0028cc917ba5814656401180221fecb14861f0bf6241c3e780172b3e1214a208d810fee3c640cb87610e0a10dc00e845a8023035c07b8115025a0d0c965894d1046158c16a8bdf059e2f9c008834303de10f448e80ef17a104b606b871f01ed045606b80f7025a1c7c08a412d8e3e18cc23292cb12824a746da87e50ac60b540da801117c103de5d18b9f01ee0b545a340f78686158c5bc839f01ee00445c040f796da1c444df40d781ee035c62a411585aa2ffa07cd7572c8503de07b80f9022a04b416a8bc2822b03dc07c8143003b567c00e819f155a0d4c0888407022a065c0bf80a32d7e5d620a1cc03025b118c31a84ba825718d41f540f981f203da091d5ad050503e616a80f901ae2eea00bcaad002e044208ac63d003a067c5568353022204c40b581e1139103e63198465097503de5ad80d78ac6035a079c1f11af503be15d875681d301eca6c40db92563e2c01840d7814e2aaa067c0052f463302064cded1da503163888bb4816f0014617887f18b902d669b8833016a28b4284923e816b145491c409b800a344204cc0e908b2124c10480d70f29024e39b802b0136171c0f584e309d1023e98c82ae80cb117c02fc76d11e5016e0028cc080b331bc6da8c868087001468e403d800a315a01bc00519c100d60028c008053001464a4027800a3492010c00519f9003e3d191a880170d54ba54007883a573a002c005006a0322002c007000a010c01081f30a5a003c07b800b004e18bc226800f00860014010852d006e2bf40038029031209043848711018a30ac1ac8c22806f00d401e8b0480430084013862f0016113402c80368087003c5eb8021004e010c0058005063a002c3178827089a185c0f7800f000a0c142ce85b5027a051409f8d5b009a030c47c89410c9a193c49b85df0ab630acb8e8c2680b304ac0b381748087003c0108bd70016003c0e38cae8043003c0104037801e32ba005c00b001e2de2013c0071986003e0078617004e001400380370baa177c2b9814710a63d6c47d8765008618946f78d0f0ad216642ca8055035614a4327865b0b3a001c6894043806e003c013975f0ae6010c02d8d4510b225346af8709028e001467c852d018a16742db40438baa099201bc00f2ebe185c01a8027006e18946f780430ad2291447d812301b618bc2574043806a00140038371008601642e9855d133a0fd40958aef0e12031407c4059806a010c0028b2500520e3404c80b7162a0c745744043800e609201bc00f2ebe0162007c02700ca177c2ed85d5001600dc0078b95088e185400580050ac213142a58941129a208c3c480f32da6010c5c587750ee211d41a7852d08665d945a3404389be60aa01bc00b173900a62ea803c804f00140148037008618bc02f81ef0c2e111432688f911f6214c2b9808f069e009c235835b26d6229438d82b509660452013c035000e2b44013852d161d023e31786170c9a23ec429970f0ae64a9401a800701de5c640138f2f163236c458d405f808618bc01b80290016001402f80b501260624079852d019d017e30a80350052010c01b812d0c5e11ac04783d702c2001424081890286040cb5e800b088e))) (q (ReplayFast.packedGroup 6 0x160ae80ff057200bc0818127023e15242a3802b0a5a36cc165962d1b1211dc0a581f3077a566402580050939012e3e087b8800b107424c95af29c206fc189800512d9001e07f802f02ba040c15c8db305ee17fc2f981f308ee0a0407c85cf035209e414d811f0096155c54283830e56001c25940f9805e057407f82b901f21c6c259841d080658f207cc02b01fe00bc0ae819d05ee18ac29681f32c5a058c3758751123e248494e92a501f206f4491816e81f31f943ef846b01f24b2c173419d8a5a156c12f8189004e016c1318a1f006d058e017815d077a03fc15c912b0572040c23b852d0296058c6d982f70bfe17cc0f98119050206742ab8a8507061cac899419d82320ae42a2804b1bb609e40ce94e12265067601889f101f205ba0b1c127085a24f20aec02f01fe1cc41b88477057244ccba580fb80520cfc01e40cb85f60cfc189402f805e01a61b880fa805f200c07f82b9060a1204081828f25de4bc40ae82c3065e3754a15816305a20ef410980e710920a14143819d2102497c827901d00d202c4017819f0195058ea1583bd10920a14143816282bb03fc15c820b051e00ac00e828125de4bf40818803057236cc2968d8902ba09e4070809f023d057630e94e106ba05743889219232242a41a18005028e083a105c103090200ac296820b0442386c07289c6851f03fc15c802b096610746a982b906562a7c40183c324360074137861d06ba05741a1802082bb08ac0ec8d45062503fe01580ff0e360dc454f828f13ca05741e1c371003a18741378021031200f44dc803686bb07a40b7818113720afa147c481069e4a5a07fc8ad01fe03ea13bd21b034209da07dc73101f509de187816f14e607620d0c33f0686063207fc803077a03fc1a68103066650ac9328481066a36cc29681a1024e047c811854709ee492a0d0c28504de0a3c2aa419fa9ca20b20cec74524c61d14281902082c73f949038503242903fe07f852d25e24bbc081848110060d340b1819d065e360c14786ae833b10cc36e83fd0f95058e14986ca81ff36cc17b84310206200c1de834d024e047c2a3866681f7200c8cc403f9aa200fc28184f7249100fe92e850f246500ae16a802b007e1ff424296490572150201fcaad29a603ec2f28e2102d2058c00b402b877a0b5401f8dd115320684b3f859310060dc439880ff01f615c493e88770056408c3d7850d249500fe01f847712e60b5401f8477033e10141de814b2c5a0ae4971841d014e2ab40888131033a0d7413b817f0c2229ea13bc05500a61ee4b5f82a8807f0b5401f84c9002d00fe16a8803077a0ffc05381ed256e07ac0988169033a433413b86110536199c8d1947b007d0f061e08fdd1fc10f064d4850d0a0247d21dec2d501350e86388803c871f118c9e58ed681b303644f28b5a81b30e3c1d083bd1776110431984e708ca036424782dd09760f0457040d987ce0d7c45880d911650ef65df89f90c6e025c16e8c1c874331542328633077a0e845da84bb15ca0f060c3980f2d3a217439d9852874311046da960512a6256c429882320da563409e8aad15950e3e1c783a0877b273cb2943a187423154220863309ce304c1878db512a6214c9528d5b1abe030c38488bc87431104acf810304ca078c6da895312b6214c4118d5b2b1a030c33d8312871f0e3c1d0959f00790e8660c95ad18a90e3e22084650fba254c4ad92a5103a208c6af841d1b8e123c3a3833b0e760e3c0818d82871f0c3c2b186e8871b042c18c438bac5a00721c4c683044507160e28338840f112410382e2870f0dc425b43838ce619f2166c2cd0bba09f2144c7c929de1bd451d424f806e06241eb805a82870a240a14195849e06521c0c41b2c6d0dee2728081113d0de61288eb905910246295804b099d00061d5875517ee1e3c000893910fa02421bac635030e1a22002c0051b090dce00293b286e30014ba742b9800a0ae21b6c00509810c46002831086c700149c54361800a5f021acc0052f590d56002979886930014ba14347800a5e7a1a2c0051e790ca60028f34864b00146754323800a2b7218fc00513f90c4e0028af0861f001460f430d800a2f3a17dc00515fd0bc60028d2685d7001463c42e7800a2e1a167c00519590b360028cda8593001466942bf800a33ba15ec005180d0a0e0028b3284fb0014673427b800a340a13ac005193509a60028d2a84cb00146304263800a348212cc005181509460028d06848300145a64239800a2f9211ac00517b908ce0028bf0845f001458e422d800a28da115c005185d08a60028b06844700146624219800a3322107c005196508360028ccc841300144c841fb800a2cda0fbc005162107a60028b3a83cf001456341e3800a30ea0edc005178107660028c468393001462e41c7800a2e420dec005175d06ce0028b98835f00145be41ab800a2e9a0cdc00516e5065e0028c9e831b00146424189800a2cb20c0c0051a1505f60028c0e82eb0014651416f800a31920b5c0051a31059e0028a8a82c30014646415387fa3a3a0a8c7a926c9053631c8152828b1f443e981d08287091c22a92d514ca53c20a0c4192a1104b619d896105b20b6c81d412b9f7a450c28b9140802f0084008c0050146005c00882b9025a04ac51b8b7d19922f7465686350e3e129c1f58eb9185e0f4c0cc885d014e) (q (ReplayFast.packedGroup 6 0x5c64059416787c60e5a06bc24b02ce10fc0fe8049077a1f7404d827518962fd40d9875f06a618dc06b84e705a6322213ace93013506ce1258167087e01241de8c4b17ea2c841a980e70c6e1adc20f84e719ae322499b92c7036622c43648cb68497059c232867082cf026c5ca81771642026c3ee8e9301362e54ac983bd17ea312c3af816714d908963e3884b0f9506ce4a9885d1166590c6e18e452dea36dc38d80f1075a29fc23d8cd6832318ec3ff984e830b1c141df416b830a00da058c63508c607c4220838f091e22c445992a10462214c10d8d5b032202c41d8416788c622c445992a1301e2e5cac98d53189e279420d8ab10e220d0c65c81830cc60adcbca8c8a82c306340cd8011273e3884186413b8c3a066c30c8d9904e900fe1a9813b007d034e2128353073500fe202808d08f21144b1e83710e6216c416f80a708ee1094211822506a64c14124824b05c6231c98b80d30ac2039c01a82ff0a8a00fc0b5816102ce0a3c0d940d386a604a409380d31b5d0b8e37887b503da07ac098817f27ae1b9216fc405011a109422883530a410b2e30e843f091e5ae4459876507490ad6b8792ed0d190a3e30e8a57065502862b280a084f3110422581d8838f071c107843f035d071e21d8445038d09de1da9056842f11a40f888a5056a085a111c48304d60cc2103c45703ea0d7ca7187ab114650c43708705032b1ddc0ca83988363200432f415584f20a3c0d882cb1ffd053e2008d30826b027cab340af828a1ac2050c35d01520e34093403b81420d2c01d40a187d2613201dc3e904de02846d18475069e12749b3841d2c621ed4155803b029d02861f680a08147076cb4e816e814311ec4c1963c80db21940369085039e428203fc155026a2dda000c6cf0001017602e90e92442072c7ff405d80ba436c0e68fe680bb073c0eb8fb280570f641ed82ce801b083c13d86ed0591002ebaf81e70dda0b9a002c0a1000a11840058671005600f2005c01d13ca0032002c00d000a002c4f2819a80170014015830f0ce20014015830f2596252c4108949110e1c44220800d0016001c208832905c60fbc06182fb2d5a0c9c13a400d801600140158007001a017403f8313061e0764115846107b6163405b842916b501fe005802101461c4402e800b001a0014015800704425a1405782cf1372186403f8222815f5a1419483db01de21fc13a807f8ede01fa051c71100ba002c00680050056001c11782fb04525a1423082b7117207da02ec00d057200ac002800b1c4209a2006c0a30e22112c15c800b000a00ac003805d002e02bc110818d041e071c15b81ef0c3a357c0a38941040e569406181e9001a0b22110c7110442066c0d783db01df118415b8d5511ad02be22582fb03ce08a4117846103de03ba02ec0a30e220b7c00580050056001c2648e1b28820c24653805d14ee09da051c2df001600140158007061e07641158461014613242c1831307b602da051c22b03b2028c5ad80af06250b7e15c800b000a00ac1344277857244c2134c80306e21cc413b402b80160084982801d06a6039c0158005031209a416f82f70016003217bc61d0652389c02d42df86a60014073802b031215f4139c61d08821f646be8221129a04f44118dc711ca0bac1f18dfc84d30d4c07381e88443187422087d91afa25340a388231b8e06620f4c561136500ae00d802a8207051c6be4005800a00f425c848102060d4c54f82c325de4bc46ff860101ce0d4c4d682fc8143002c01040058e22112c25c80a10686001430e92cb1afa2684c1b8949027a0f4c20884650692221c16f8f87047a0ddc0f4820d02920e743bc8268800b001400e40a1800a002c1be81c6800b12e4240810304420bdc2ff80050992386c4f280e504e602849f5437d8e220b440058103259633b44a580c310420df413d8dbd045e2a6c015437d89720dbc002432786de00320d4c3271abd02361a992e480170e2c0468477001600f2046c1a9011a00da0d4c477089a07bc0d480292f4a0adcad2897300b506a629684b904c65e9c013408d86fa0d5c01484b91b6600140d4808c86fb5a1413192cb12824a74ad696c1004d0d76054856502510cae39196472d3a570c2098952860343747f481cd24490b2e14784fb20210a3e13c81b10a2213e480041b18a2a144c0d8428590f2200a13ccd39249e145c280925084bf45fc7e581cd217d093e8bf914703ae3f2a11fd0bf22fe073c8a342138bea5442105d5ff117907ce1be922283cb118c0cf41bd83ae42e20d0c1e7045e067e2209460833b4d0ca9c801f002607ac0f283ff02fd025e31a809682c70dc4940415d868a06342368232815b127c0568c868297037c10f412d8bee42b207fc62120ba584207cc13d1af9012e1a083290336350c0cc402f845e0d0417d400d800a00ac0c4802f00b6003400e823f2d0a010c4b28262801b00841ed861d0b1e3ce4baf803d0682010c0068028805f00844698301003a00f430e8137306e11840144007834207641a0830e800b00bc23b80ff057200ac0ae810303e614b40ce800705960014201849d083a56bc19792ef25e21804142804b01f2442416c917281f300ac07f802f02ba07cc29682b90596012c002810308ee100c24e841d065e0a14ad792f125de18040038119049e04b2025c22b02de0c4c1328a1f03c5) (ReplayFast.packedGroup 6 0x3fa007c47b001d019636880648023121c00840dd880e3792068c62706cd033e1a98848816f608c23340918d56024204cd5970009024e16a80048113112c15d406f83e235fa033c0130111019603784dd04d9018e67f886d17d500361a7800c80bf141404d401980ce08d2006c019026e1f54031800d038e006424180050572017c010802b00b60d14246806700ca07dc6a182e680cb0d6c03240678646350c12040659162085c0c4405f8faa0084032800d0032102c08c805f03560ee4173405f80ca0064205805f2ebe0f5413e406580c6016a02fc005068a00341ac8757016603d404c8238801b006400280630faa019c05b800d00be03740ef405f80c6006403387d5000a02dc006879b080e1c7404980d103bd003600693050056019402d8345019e078c02f827c819f1bb40214065805608a4189828300ca07da015c02b04e90306b1282b2801b003411740b79f021c9c31f879b1b3250a440a93331ad1019e09b8019816e018c15c863f0f36019c3fc801908b2038c94587ad0bea227200cc063057202dc00c80d3018200141a5837305a2033c0f88199068e02cc0cd406780c60ae405b801900ce03041a580050faa0ae407381410e124c1408c979d129a046c411834101e5046e1b98d628233186430e81aa80cf019c00c40f3868e0582069c005006902660028063046a0f541ad879b057a0b94b86813d01320902060c79b08fe228c0d383f314361e940608e5a80330d2c002837300c6034c11a8323061a0f6c1a08d4310fe090400c82bc81a700a4067c34b000a0dcc05b82d100c6371c459805b254a06cc0678019003902de3ea802100c61f5406980f304560c4c1ed8007016d03ce002837300c6110401480d3067a02dc24788b31386016a069c7d5000e029c20381c300c60ae43cd80f3045614c406983d503c503ce0538029000a04640798ab3047103ce19e8063023603cc334411b814e2acc167411980520adc19e80a7080e070c0318441000a0ae431f879b0746034c1ea8119046a366438f81ae8233101c08c93170b865e6c2e394710bea18240d28225265621043be4119814e101c15c82a907121c4411e95c881a747bc8f98fd9062247b498b82a92e66376c04d850d23d502de0318029016e08a43348312816f00141b987d504f2122c45992a500c602dc11583890032088205bc0630cd2163405b801916b5018e1fe8062819b19c401e406380c6034c066834f020f0d04014406381a603341a7800500c654041b98441091e22cc9528373003a0b2c082d2cb0079034e03196a31f02128413540cd869e0d2a031c34f0f3604f403180cd02ca00744048f5a819b0d3c3ea8021069e018c3ea80cd0f3600c42dd810709de04f4b5185a10f9e1f7408280d3074611fca9881850f1a1bdc72d893326c20e541c993131a66392c70e8e3681a700141b98029068200dc6e381a1116619ac0698853057a5ab41204105869e033403185bb0c7e1e6c3fc8423083200a46e388b31b820072066c34f00c61f54002879b040e03342dd863f004200140b981f52d4603942b0818900520d0401b928511664a941ec815d01a60af430c956d1ac6163c3b2870903b61f24082858b0ddd034e220928511664a944b785e70dee15ea031c63f00c605447c087270eee5a8c135879b0dea1f22031c34f027a18fc3ea879b00c600144f281192df2046ca15934326a64cec43c8673005204ac069830b0b920d4c08e81170706154a095c015003e05e2069c15d01360ac419d812b0342034c1ec802082371e6c31f8119069e018c00289e502362794031879b0c7e0464b7c887908fe54c445186e1035a34cca27829b10e5046e3cd811a823304649b0411b902e171a012c02506010466a14856911110006887911f0002463a069c2c9033e0b9a031c06302d205b4069879b02321eec2af8841069e026c31f87d50f361bd405382c5099e001c08d87f930060a641e09539014a00da08dc63f07ca4cb441241198f9251ec05380b480c7026c3cd81190f920e54a3d80a700c60aba08cc34f01a605b40b2855f0c7e1f543cd88410f7604643fc842730060a2c04d82c5014e0a64003819d078104662af80d3108205a40b695150c7e1fbc1f286750daa4cb439786050c12133c3828119070a534408d82a881a7026c1a796a30c7e1f543cd87cf04ce599c19b84230832109c1ae83770daa07440698703000e4d341bd81651aae029ca3d819d0ccd0dee04d913913ca0a6415296f9303e4d4c33343778f361f2a1aed7f51ead09de1ae827720b20ea483b4277875609da1aed05520e10d3e3fd95a286971f5401043498bba026a198c5810b52169c86b40db81b6195a194d0d10b0216ac90243279b8a372c0e842f981ca562a171ca53122d078618181be83af078417c402585c6075c454401f804a007c0844309863204a205ac0b50a6a026a17fd47506f50bde86990ef0e8243d2171d00b039e3ed2145c02d2a8e14fc9a64285a37631020eac3e7100628142d08005050a01f49fb828b2112449c0ea912c85170a2c0df42df83760d8c86a4119813e0254089811912310b4e98c9495065d01fe0e1807e84eb07dc1ea822882ab14cc0aa809a8497567c00240d78c4a18742268853254a29141028d5f0c0a249204dc0d719e2565c04d41fdaeda44e206bc0d71a26592c04d41b383de)))) (q (q (ReplayFast.packedGroup 6 0x188c2b195ef1c3601640e3833b02e2057c9988bd717c20f6c3348bc9134a0712047c06713ca071c5a3406780b2071c03380dd011e04f40a48bfd0ef201641fe839d052e06fa047c059089a0cec047845f07b212246a588b2811f0d341a981c7022a0cec8368853116609846be80c5120e6052033c1c700ce2ff402c81c706a6023cb568859129a02749658bb2813b01642e88a5c811f01640e3835706a62edc6088bd280cf018c1a6873100ce0f4c08a85a106a602742b286f701564c1c2998ddb011d0276031805902f202748bf4067822a158c1a6811500ce293ca02406780c6095c02c8179013a48a41508066813b0d340e381b480cf48a480a926b054603fc93940639d1a045202cc1c700b22b5c02c811500ce592c59780630ac6039475b870913ca0d4c5758b03137e0d3457c408b8e3e2baa033c1c700b22b5c08a85630c42196402c8357162e016408a863b165e11c42b180670e1252bc061833b08822b0424789cb1165019e02c8ac1089a0cec0318463091e614c459406386ae2c5c02cc06713ca04542b1961100b2229c05480d501c236a404e808b02aa1bdcbf94059822a158cb25865d1b520274054854d016a1a9c1a987bb05321bac384810d0186048cb08862b0c4250441ab83ff03d6600c9c792fd051a060c1778339016e54341ab80b703d6060ca31835703da04f40e3835306762144441805903e65984056806280b3016422081ff16d9016602c8cfa815304542b18da9013a1884a0881c706a6040204ec1150ac604b43108117015202740974123822a18842b19411038e0d4c09181019d6e0484080801503661bdc29983832929040608a856302420a0408089c08247045406180d501ba18842b194112c96071c1a6962107f604f41db81eb03462ffc220812303fe2d1a091c851253a048c60140dd838e0d5c5f5408bac420fecb0983b680cf0454310856306a604b404580a92822019ca9986f702aa4c6406e408b822a158c32e964b2c221884a08835706a605dc008821d0dd660bc053834d05460a640568a4f03d607b40c18131029603840bf87bb050a06dc2a687110115052e1ab81152c9602b42b196110c56071c1a9833b1d6e048438480f10452052cb6b886084532f145db85b317e5087605381150c42158ca088155219a0442045d275245a472480f926101164a0a0fdd243246605b47fb41e79f9e4574095916c83cb516c2e541e183c2400c809811b1fe907860f0924102da48c20f0c09b0256495a0eacfcb22ce05b48bf41c785aa04520cec10b03c106160c291f9241206747f0419b8336071a0c8ce25003a44e40b380068287059c1064097804204dc04b800d07e6045400b8a050322050c0034191800a005c08a801d006a02c621f97e90e3e22cc058890904c9025e09b8191031200741e9800d012e0454002818d06e619c40b3800704ca075489c418d831a08cc128846d1b1e217495289092596076204bc005032206240068021003a0dcc1ed8019045a066404b8218832300140c8801d001a079411983730031079630e81af134200a41a080b103ca07ec0a38218835f08bc0c6820f1d3e09420c8c01d001a00140c8822f031a094411997bf10ba4a9496589cd03b1064622683731342123445989cd000e076c1898d7904c905ae053966f023e156c06182e0805700ac112822e808700140b580348017002c0f382832ebe08a2005c04300160b3c0d78dbd10a200149508235043a550c10c800d06d9002e00580428133062417c862101321e4c5608ad705162bac226861d03222cbc1ab85630362039c13e8cdd04ea12da145c26b03122cac14582f915824b2c4a0929d1b6a00ec585428b95f20cfc13e81910e620d5c899427d8e364dc44fa42758e1252c204cc18906ae0264ac881ba84db294c1718af484d72cbc133d64b031109062328026844b00ac16483d7041d08867e0811b1f7d00060009144843b08d475c82ce8417016c01b83d500410616105818500be3f6a105cfdf013647da0e3d155038e45ea103d475120a049a0f9cc5913022eea0efd1471f96072c85f41d78e460c5a0d5c31b035648842d7922a835716a40f940ed83ae11c452181ab162e5d5cb2180ed2eea225a0ebd5931582075c58184710c6e039c2b1835303be59cc10e41df90ba4a8448488b10f05075e0d58b1681db1f740768b0b088e18dc0f882d1148618740d58b170d76527c1ea84d91162357ca958bfb0ed21dac950823105da1bec36382c1043906ae073856306a606c409280f1112e570a077cfbd2282073485840898e220d0c23282b701de198c04489530bde396208ac0d306a606ac08a861903ae118cc1b80cd16b5075e1ab80208357279415c411585720d4c1ab8005022a09ec4f281aa822b0d5c0108353069a0d5c15c8ebd022a001400e871f0069045600281d9022a2d6a0e4c1d904ca0e3c0ed41ab839206ac38f82bc833f09ec15e8d7905e1066e0eb819b033e45ba0ebd15301ea45420e3c05f22e106ce10580e2834b0d4c0eb41a1801a099204dc50d0135067e285809a833b142404d419b8a0e026a0c2c513013505e62eb809a82e7140c04d416d8a02026a0b4c4ff0135059627e809a82c313ec04d415189f2026a095c4f70135047627a809a823713cc04d411989e2026a07fc515013503d6288809a81e74ce416940e38ac6) (q (ReplayFast.packedGroup 6 0xfe437b800d075e05b2016c0390552003c252802d2d6a5b54380964f0ffa58b400e803907f25ad438486eb0dee0dc40d4855b0252153418c8185019606740ef402d80720aa400787090dd64d9c04682f52c0e5dfcb1c845d0dee04a408f85450dfa156ca948371000a00e4062874b03f6247c490809d253a00b40be820d02ea0afc0f8830700c100b600296430069004e34082c70265003e01c82a90072004c12a80130072039c08f81290ac20354a94950b0282107c356802d04921bc409a8a3d133e4bd420d800f1b8a0c9c9b7823b27ae4acc44087f4801f1bc42b0800500061cac086800f0a7604e4322860f0a86026a09ac07b00061cc409d86e480f74c1404b800d00f5035601c80e72a164c1440187bb012e003437c807b802e05c40c4401f807244e48c9874722f1004e37b80130072007c0948127009e035418c807b1c5a267c9a1809b1b92551a03dc00500720424306807b02da129494b87b502fd007e0098039026a007c0c582690136003417f418b8072129422787b5093a108c21284790e621c1c378819509ca0e840f0401f800a00e4aa38547256e047ca94801f02da129494a92970f6a5b0c0bfc4790b8e0dc439881df013105b601c8007225244b40b68fba826b004c01c824d026a551c2a3811f1b92267a09ac01300724f3c04d93452a72286446a812b801a000a009c6ad0072376c12d812b002604d42b09345037e07b40f08711062505de0f1833f05d505c600280030056010c00696ee82c706bc11940ffaf8a03fa0acc39d1bd60e9a09dc7972eed02a600280a8822f007413d82b5041d043601c8db90dc65cb207fc22f01fe0942064c7a5034e2942059c0390db22892054c23507222ff2001c0210882045c00280391006000c134873101520dc41a08175061a04ec25b87090e8a033c0b18247053a0d1c91740039006008408b810d000a00dc059803500723bcc1828003003a1f9c01e871124320e0c0758d531c364cc420c841d02ae267c19a40039bda1104002861d0e3e0794bf4818f031622c445992a10462214c00180c88167001401a80210686045c08681f1007a1f9c0ac801d041602cc02d41658686078c0a5c7e702b2004208bc021031211040028116829300e489c412f800a00e41b18a4c821b00140864051afe600e404f8050825b03c422281ef06b64f8c3c38db52bea254c12e8315254a0cbc965830e82570aa415880532cad03be04280ef039606f2054c7310151048e0a8913c80a301440944121842e214208bc027004200dc35b8034822b0b1c11b9430821b0d541b08232820306ec1b190b521760474859407f87b608aa02bc05d00fe00940b280571fd503fe13d8965041d038607087b701c503868f680e1219d038e198832881c316a48f740df807204a206ec3d92892446a06bc3512b7502de20c95b88137026c7e291530256458204dc221013605b48a740ad816e02b2062d20323fa046c90640bf817e02e42ab40b7816e3fe408d9006816f05b404d9234815b491492c812b202d02a61b8921a813b3f5409591d8811f600c4b9406380c658b467d40638ac6188c94580630152188c9458039040e019c1a18c5480cf44b489581512251018e01c80e51c3604a402381b300b300e407281e8807302dc031833b038e019c0568059018a110401c848f1166045405b856301ae2e7a02cc0c5016e3af422080ad00ce01640e3808f07b6018c5ed834d1996289c635408f822a02dc07288bd013a023c1a98383015a13949988067069a3ec40ea82a1228d036606c8c62816f031408a964b00ce02b468d80ad038e019c01c8353016e016419d8441091e22cc42996ab16b618643888d62818b019c1ab80ad19f502de05b81150c4658a4056806700b2070c0e3834d01561cc47d8825f29ae093a05bc11500ce02b431196291a3601641a4834d0e623ec48bf40ad9d26045204ec4c501c501fe87490ef02ca3eda033c059013a01fc3bc80c5098a05e46dd8067030e16840e181c7015a06e485c40ad813a045403f8779018a131431085a106a602dc45e838309ca158c1098d9d11ea01640e1812102aa077405640b780b2027408a807f0ef2031426281791b76158c03381870b42070c0e381170536037405b81550376519c03e829929d6216a06ec0590386071c69a90b8818b04542b181b6813b01fc4f2806700b20cec04e808f00b2019c1ab8b8b19f20dd42388cfe816f04542b1811702aa02b6a7580da811f592c08a407f80b2019c0c386350b420cec04e834d016e01fc1ab80df011e02b4b4e408f80b20d5c0478913172501fe02c81c3038e0d5c08a890700c606ec0bd807f210502de1a6833b00b2019c04e81870b42037405b80c481bb04543118357038e0d4c1c1856301ca386caf7974d015a037405582a509d237ac87c90eb02c243c206ec059038e0d5c09081c3015a34ec12f40c5822a36941a6833b00b2019c04e8357015a1cc48c640b7822a1c2407288bc815303941b7409db01e110495088b12fd1023e02c835706a604545bb8c25196a11244838063194a32c49be93b92d55019e03381c7168e023c06e81150c4601640e383530676158caf7809d17be2f0c1ed8669069a2f4204ec353038e2eec19d8059022a03742208a7501ca02a404e88bc815301640e38bfd12ca2f5a04ec353070604546a9841d0832) (ReplayFast.packedGroup 6 0x13c0604013800a00e46da863312a6256495288632596076c015822b025a3a62007c189001a000c2028039007e0024053814f0e9a003c00982b305024fa40354013880a002401c80a7029e044415980530e6d003e0048039014e231a004c009031200b4b16801f00b600743368859129a00740a3802f0026010c007828704ba19b46be92cb10a21c2444a80cf03c60f5c2349640805f007400f800f050e001411a81471afa1c2438880cf03b5007e00f802d8026000c3ee800f05260a440048005001a09ac1b181bb01de3eba00fc00f050e0a4401c84a50f76023a009c03900264a54009800f04de00e400f819102922754003401f80260d7c007828705221eec94980608027003c13783a3003e004c003800f050e00e48818293052244e48938fbb0f7600cc89697ff2269004e982801f001e09bc14382930522002400e8061012e05248a68fcf005e072c7578012803f007cacc87b50f76146400e800f05260a4400480392b9e06fc0ad813d1b12501c0bd8d7d033a015438488a0803f146400e800f04de00240028209064609ac14782fa802b00e412282530005002600f800f04de007c1f980c9001e00b414986f70102012437a8079000a00e455a8aad071a09fc0048129002a042429e80bd01361514a3d84cf0f8e0a242c887ed0e0d00b600f83f3014e00e408f82ef03d5007e0078aad022204c403e829b001e007c20286db005a1bd43dd8005022201f4556813103821ed499592fb083615bc0e88a33003a1074143808f03061bdc01c85410526047c078941701fa0cb4011829500aa1c1c05687091abe2504950806d046a1db45fe406d86aa37b410f402dab36007a015c00503b6078c0c98264803f003c00f82710256001401581c102622ab2015c00f0522206200fc00f05220a4c36d932b00fa07aa007c01f001e001401c82a7014e00ac006818900da5dfc982801d02e2094c12a818d0e1209ca015c00f013e0a7c04a801f0dea0a9c015800308a2069401c86f1094a035c3dd87b506d21c5a015c00500720454099801d2c72200ca238eaf12a6050c01581672d4a08d2015c80300725dcc0c88105041d007e00f9599000a003c15380a7005601b404f8039005a0434134402d800a003c15380a7005601b404f8039005a06b43d180d5133e5eda016c02b003e003c05380051bd606e40fc836500e611ec0164073800a003c15380a7005601b437886f5053e0f2409d87b102b203540578e1b08b501b63ce847f001a01cc1e6402b803e003c05386f1054e1bd400280390056000c3ee800d04d604bc1b181bb000e439424182231f120892015d599003f007cb16800f054e1ed400f80a30f76025405386f10dea001401c8803001a46b40dd809d000e088c1b482ad090600ac036409d80720294071832480db1ed43dd867727ae1d8c04894d08057001400782a70f6a007c05180a7100600340dd83630fba09ac0fa80950de21bdc37a841b085601b415680cb0cee3cc4015809d21c1032e01c822306d6001c10880a5059a434a036c42b0836051401c88710d5201b411180068147029c00283cd0a32200c23f800d00e70f241b281b8803f1ed400782a70072007c03084732531018604b8802803f003c15380a70f6a007414f87bb00e603e4030826b01961f7400f84751005018600780a7054e1ed400e829f0f7601cc07c8061000a010c08780a30242076a051c00f053e0a9c3da87bb014e01cc00e80f900c2010c0878121026a028c6be813d028e0e7411540a38186003c14f82a70f6a1eec0538073003a03e40308043021e001439d87470d3e090c051879110ce00343fe82770e6646b404e81d9022603748af41358c3a11340028ced040a1cec428885301464a84459800d0ffa3ae4706825082431c4416b8cec821f25c48624061803a001411c81e303ee05dc38f82c900861ff423a8061057d03e601c80a503c607dc38880f900d901ce002807303764ca41ce96cd001504164018039005229cc01340d5807209a2062c279000a00e40b781d906fe076a05bc01d089a02dc001800d000a020c01a81c9061e076418f82150e9d02de001800d002e0ffc00e800502ba020c01a80b7061e076418f82650c6a1d3a05bc0391212080cb34409d8072433c81582db21be1bdc0bc82648107001496589412542020c1bc8232810700141a2867080f711341eb835b024219b2030c039253e5bd442e92a50209007e0028039064609ac0fb844d253e5b44bd283128027001411a820d12ba0662007c07b003e003c3e08013005b001c0a44013801e007c1e9802d0e12004c00e8021000a0dcc41840138d4e0a74009402d853a033a00fc00f007200b414e806105fa02dc161832f021e1f0400f407b8806003a030c00f00c200140ed840707e20ff420183130456000c0ec808303410186007802d0e22464c3e0800e805b1a9c01c829d005a120c0308dcb0446039c1c087c10f7e4dba030c039070619dc111402d8d4e00e40168d6d0e321c04b27807a805b00b42018002805b46d4bb9400f80c200b401c82a9001e1a9c378809d05ea0ba41798249023e267c38a871714961aa42418002813b00e4b5a96d50cee1c04111807b8dae000a030c02d00720aa400780610dee01ec17a826880f7200c01c8129023e54a42a281e680c300b4030960700f501860168039001e))) (q (ReplayFast.packedGroup 6 0x328464180411799004600b80a7000e004c00491ad0526024400d8071003200843da87c1005600c40198011039e42dc0a890b48067458488e83b300c900ae00b8009235a036a014c017014e001c00d8015004e024c00480251bd646b418280190f6a1f0401940258026005c04880290bfa522400d87bb0031005e00d8039002e049a00ecb5b01b2105c61640178026006c06f8015002e0554028802b003200e43e087bb06125224003830300ba00940a880568027006c009801b0166006c0cd4017803600e400b801d040d00ce11f80db1f61004e009915322c204648b74003829a000a017d597000500b605080028057084c0014029ac22000a013d5ef00050086a028002803f4f9c001401d8c72000a00dc5630005006632e8002802f196400140158c42000a009c01322be046c8a8401382a2017c8a740118006195499e8123227d002e005915f01ea458a005c15102d245c2003c267000e002c56040078006001c1258b2f00222b5c58b80ed0115004600181b1000d003e0748126801b49f4937815124c9002e0018e1b0ac600e40728129008e049400481dd00c601c46a9841b13ca58b4ac985e304d6016499e8aeb162e2c0c1a1839f011203845858af907a636e2004ce930005001e00189f50e62158c5978039226646640048007024a002c07880932b862b32005c341162d00264008002800f039c136400580ea5362001c0032c5a007400280350006003401d84750012002c003800f00720c74106807b057d003601480d3000658b400e80090016001c168800d000658b400e800f001219b4428929d2c8e009a006c22d06560832001c007001200340c08003000a08cc9828010801b002403480090482000c0058007001e070c002800d0152034400c400d8012009c0019775000d0026003800913de4c1404b4009800e00e44f98007002a0b0c0068039090603cc00781c3000a06ec1b18009002642ec85a8749217242dc2b08168802b00340098107002a002c003800f038603fa00ac00b001e070c002801d009618740b14013801e070c00281bb06c600e4857400b800e00e407392d5084a4a5c00580070072004c001880313aa0642009c00f0386001c22a80050072039c96a842b048e002c004801302a60ff400680ab0556607c98b81008027001c4ea809680173c5c00a8007802e001c00d83a10026003c0e18009000a00e401d8475080600843fe95d3001a089c20e83630376002c07990fd21f643b439f874904ae43fc879811d02e64fccc238ffa800f004c003803b003e0086069801b001e010c00e83a11bda0d5410d985310b9001e00d801d000e07640a4880300c20034041401f801e070c3fe800d025d006e00b8a330025005e00380208017004c003800f0386045c01d800a8027001c010803d000a004c1868711002e05d41c5844b0e2207c400792cb19da35f44a080c7027e013200bc00f007211e43fe9315094600740818198802700f419f8039227258b43fe801d007a004c30e8a57004d004e01e833f000a00e40be87110e4644c4ba69132800f00140098373005a001c00781c3001a005c338801b003a0d8c558801e8037121c0038097001a005c002801306e600b400d801f861a0adc3888005307260dc45a88b30c32030c3318bfd042208d200dc711001a003c5368ab1116222cc0c18187110a4a945028197273a01bc10c4017800a004c1b9802d001e076c18782651482363a009c007026e003c0e180050026005c1b18ab1090e00b400781c3002e04bc00281bb06c6004c21e8345007208e412c86710e220f644dc80e1003a0b7c867861907061ef40cf80e50176139200bc00d000d004e016800f000a076c0f19325010d001e243800f000a000c0138013000e0d0c13781db05ba01fc0624013890e09e40138003007209a400b83a10025005e01c800509aa00d2007c00f0311004e01c880325de4bf490c400f801e386c0ab80e5260a18a407595031b3200e400d8009000a029c203811f05660ac44cf8daf2f62551c05f400f801200e40078013003e018404b8691002e0f441344017802e002401c80a702a5007e1f9801d001200e401d85310a8200fc00f817502de38ac11e9662803f00fc01c85410076001400f80f7265e076a00fc61d007253dc21c803f0a8200ec00f830f0e220e1a00fca570079004e007801d000a0c8c135861d002211cc01d83ed05f6295c04683128023007430e844d001200e4030918b03fa052439f84b6801f003c008826b01321f740014011803a002401c8407014e0ac4159825d047a00440098541007e03ec002801f061a065c18782eb02ea359c20a8e8a803f001471581db03c605bc0eb82648027004401c8009014e005c0a98007016d004600e800500260044119814b0106076a008c01d0026005c203801d0026004405380090072054c00f802b005b0d0c01e402b802600e4053800902a61874203825103b24b2c4a0894b2542208474c80f10cf6030c28e8200803f00e4053800902a611a40098407003e09440ec92cb0e2225044a492a1110e207c74c80f102d5007e01c80a70012054c0664011803a001401c8239059200440b280b0802700dc13180390012101c05382b104ba1504970963d083a11d401f82b3000a004c0be816f041a0d540c992cb06b6250495088951d320eec078877f0cf6) (q (ReplayFast.packedGroup 4 0xc01c801b010a04a4009854d0169000e001800d0036001c00c87c101dd000e04280130016000c00d8039024e04a403b800b0a9a5a0a009c0130022005c3a3917c8027007400a8013039a004400b87472179004e009801700221d1c7e4401d8026006c00a80390252049c1818d3d002e1d1c00840178072006c0098129024e45bc7e18015039a074c85b83032121004601c8011000244ba008c039225a002c006801b0dd6004c09381291f7602e402280070022074c0119088802b003400340138156002a008d0af039a44b2006c407007200b400540018dee0002005c017001251d4000801b0016005c004947522c2000400d917b02c245ba000c013002e0054048801b001a1b54013933125e219940858017001a006c00a802725e2009439882a7012600246f591ad00725cb4a9a80db001a005c009802528f60a9c00d8015004e4bc400480931bd61cc401c972d2a6a1aac05382930d96117436a829f10724cc4048866501860254190815f019e00bc00391ad0062019c00082d9003a3112006c017012600240128deb002a46b40538293003600e4013800700520044199802b1f62007c010800c8057005c05382930072024c00480251bd600a40088333000e006c0bc8bc9030e0bda010c7b50f820f3401081ab18fe0f64639402198ee) (ReplayFast.packedGroup 1 0x80110006002c00d80ab1f861d047e540018012002c00280ab0002006c0aa4005803600e4002800e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38868 : (runProg 6 (evenMask 217) (s38868,get4 s38868 0) p38868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h72 h80 h84 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3309 124),Z6850,(R u1 Z3 1)⟩,⟨(R Z693 u16 16),Z4366,Z7654,(R Z693 u16 16)⟩,⟨(R u84 Z1456 84),(R (R Z5287 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2320 109),Z6224,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3521,(R Z7162 u64 64),(R u65 Z130 65)⟩,⟨(R u84 Z1016 84),Z4562,(R Z7839 u64 64),(R u84 Z1016 84)⟩,⟨(R u93 Z1593 93),Z5535,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6360,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3764,(R (R Z7398 u16 16) u80 80),(R u72 Z332 72)⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨Z1827,Z5732,Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R Z6506 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,Z4084,(R (R (R Z7471 u16 16) u80 80) u108 108),Z511⟩,⟨Z1328,(R (R Z5130 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2156,(R (R Z6042 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3011,Z6654,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,(R Z6877 u64 64),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4427,(R Z7698 u108 108),(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),Z5430,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6268 u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3582,Z7227,(R u72 Z180 72)⟩,⟨(R u84 Z1032 84),(R (R Z4646 u39 39) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1655 u80 80),Z5576,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6400 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3827,(R (R Z7419 u16 16) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1180,(R (R Z5013 u39 39) u103 103),Z1180,Z1180⟩,⟨Z1850,(R (R Z5823 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u56 Z2794 56),Z6546,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z545,Z4138,(R Z7500 u64 64),Z545⟩,⟨Z1359,(R (R Z5167 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z6704,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R Z6970 u64 64),(R u1 Z45 1)⟩,⟨(R Z905 u20 20),Z4472,(R Z7749 u108 108),(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5456 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2421 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3635,(R (R Z7305 u16 16) u80 80),Z244⟩,⟨Z1065,(R (R Z4913 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1736,(R (R Z5627 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6434,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3873,(R (R (R Z7437 u16 16) u80 80) u108 108),Z465⟩,⟨(R u56 Z1210 56),Z5060,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1956 102),(R (R Z5970 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2850 56),Z6578,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z564,Z4203,(R Z7549 u108 108),Z564⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6134,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3096 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,(R (R Z7070 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z954,Z4511,Z7787,Z954⟩,⟨(R u29 Z1555 29),Z5494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R (R Z6329 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3719,Z7348,(R u102 (R u72 Z286 72) 102)⟩,⟨Z1118,Z4952,Z1118,Z1118⟩,⟨Z1800,(R (R Z5682 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6470,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z495,Z4050,(R (R (R Z7454 u16 16) u80 80) u108 108),Z495⟩,⟨(R u93 Z1286 93),Z5097,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 (R u72 Z2069 72) 102),(R Z6004 u108 108),(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R u113 Z2934 113),Z6612,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,Z4314,(R Z7614 u108 108),Z605⟩,⟨Z1440,(R (R Z5250 u39 39) u103 103),Z1440,Z1440⟩,⟨(R Z2266 u60 60),Z6184,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6822 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R Z6855 u64 64),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),Z4381,(R Z7660 u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),Z5297,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6240,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3533,(R (R Z7190 u16 16) u80 80),(R Z163 u8 8)⟩,⟨(R u84 Z1020 84),Z4568,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1627 u16 16),(R (R Z5543 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),Z6368,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3771,(R (R Z7403 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1154,Z4992,Z1154,Z1154⟩,⟨Z1831,Z5742,Z1831,Z1831⟩,⟨Z2734,Z6518,Z2734,Z2734⟩⟩,⟨⟨Z522,Z4094,(R (R Z7477 u16 16) u80 80),Z522⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2161,Z6052,Z2161,Z2161⟩,⟨(R Z3020 u60 60),Z6662,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R Z6900 u64 64),(R u65 Z32 65)⟩,⟨Z776,Z4432,(R Z7714 u108 108),Z776⟩,⟨(R u93 Z1492 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6278,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3594,(R Z7286 u64 64),(R u72 Z185 72)⟩,⟨(R u84 Z1036 84),Z4651,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1659,(R (R Z5590 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6410,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3843,(R (R Z7425 u16 16) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1190,(R (R Z5029 u39 39) u103 103),Z1190,Z1190⟩,⟨Z1857,Z5842,Z1857,Z1857⟩,⟨Z2831,Z6554,Z2831,Z2831⟩⟩,⟨⟨Z550,Z4152,Z7516,Z550⟩,⟨Z1368,Z5177,Z1368,Z1368⟩,⟨Z2198,(R Z6098 u64 64),Z2198,Z2198⟩,⟨Z3042,(R Z6747 u64 64),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R Z7008 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z921 84),(R (R Z4481 u39 39) u103 103),Z7755,(R u84 Z921 84)⟩,⟨(R u29 Z1508 29),Z5463,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R (R Z6309 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,Z7318,(R (R Z269 u8 8) u38 38)⟩,⟨(R u93 Z1082 93),Z4920,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5638,Z1753,Z1753⟩,⟨(R u49 Z2587 49),Z6442,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,Z3877,(R (R Z7441 u16 16) u80 80),Z472⟩,⟨(R u72 Z1230 72),Z5066,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u102 Z1966 102),Z5978,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u56 Z2859 56),Z6586,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z569,Z4211,Z7557,Z569⟩,⟨Z1408,(R (R Z5227 u39 39) u103 103),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6146,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),(R (R Z4522 u39 39) u103 103),(R Z7797 u108 108),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),Z5514,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z290,Z3729,(R Z7363 u108 108),Z290⟩,⟨Z1128,Z4956,Z1128,Z1128⟩,⟨(R Z1814 u103 103),Z5692,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2626,Z6478,Z2626,Z2626⟩⟩,⟨⟨Z499,Z4062,(R (R Z7458 u16 16) u80 80),Z499⟩,⟨(R u93 Z1299 93),Z5104,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z6014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2953 62),Z6624,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z615 u108 108),Z4322,(R Z7626 u64 64),(R Z615 u108 108)⟩,⟨(R u84 Z1444 84),Z5258,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2298 45),Z6196,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,Z6831,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z6863 u108 108),(R u1 Z18 1)⟩,⟨Z722,(R (R Z4390 u39 39) u103 103),(R Z7671 u108 108),Z722⟩,⟨(R u29 Z1474 29),Z5418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6248,Z2329,Z2329⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3564,(R (R Z7194 u16 16) u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1024 84),(R (R Z4622 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5559 u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2522,Z6382,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z385 72),Z3787,(R (R Z7407 u16 16) u80 80),(R u72 Z385 72)⟩,⟨Z1161,Z4997,Z1161,Z1161⟩,⟨Z1835,(R (R Z5763 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6528,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z530,Z4101,(R (R Z7481 u16 16) u80 80),Z530⟩,⟨Z1350,Z5143,Z1350,Z1350⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨(R Z3024 u60 60),Z6676,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R (R Z6934 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4443,Z7736,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5442,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6288,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R (R Z7296 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),Z4690,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6418,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3850,(R (R Z7429 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1196,Z5036,Z1196,Z1196⟩,⟨(R Z1868 u108 108),Z5942,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6562,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z556,Z4162,(R Z7524 u108 108),Z556⟩,⟨Z1376,Z5208,Z1376,Z1376⟩,⟨Z2210,Z6114,Z2210,Z2210⟩,⟨(R u124 Z3080 124),Z6766,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R Z7030 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z925 84),Z4486,Z7770,(R u84 Z925 84)⟩,⟨(R u93 Z1528 93),Z5472,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6314 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),Z3652,Z7334,(R u72 Z275 72)⟩,⟨Z1095,Z4925,Z1095,Z1095⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3881,(R (R Z7445 u16 16) u80 80),Z478⟩,⟨(R u84 Z1238 84),Z5088,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u102 Z1972 102),Z5988,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6594,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4224 u39 39) u103 103),(R Z7577 u64 64),Z579⟩,⟨Z1412,Z5234,Z1412,Z1412⟩,⟨Z2246,Z6156,Z2246,Z2246⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z7105,(R u65 Z115 65)⟩,⟨(R u84 Z968 84),Z4527,(R Z7816 u64 64),(R u84 Z968 84)⟩,⟨(R u29 Z1569 29),Z5522,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3737,Z7373,Z300⟩,⟨Z1136,Z4961,Z1136,Z1136⟩,⟨Z1819,(R (R Z5709 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6488,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z503,Z4071,(R (R Z7462 u16 16) u80 80),Z503⟩,⟨Z1311,Z5109,Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z6022,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2975 124),(R Z6632 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4330,Z7638,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5263,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6204,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3257,(R Z6841 u108 108),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3329,(R (R Z6868 u64 64) u108 108),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4418,(R Z7681 u64 64),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6258,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u84 Z175 84),Z3575,(R (R Z7198 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1028 84),(R (R Z4628 u39 39) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1645,Z5566,Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3799,(R (R Z7413 u16 16) u80 80),(R u72 Z392 72)⟩,⟨Z1171,Z5005,Z1171,Z1171⟩,⟨Z1840,Z5782,Z1840,Z1840⟩,⟨(R (R Z2782 u120 120) u126 126),Z6538,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z541,Z4122,(R (R (R Z7485 u16 16) u64 64) u80 80),Z541⟩,⟨Z1355,Z5152,Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R Z6076 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3030 124),Z6692,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4450,(R Z7741 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4906,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5611,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1200,Z5046,Z1200,Z1200⟩,⟨(R (R Z1894 u38 38) u39 39),Z5960,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u56 Z2843 56),Z6570,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z560,Z4187,(R Z7538 u64 64),Z560⟩,⟨Z1383,Z5212,Z1383,Z1383⟩,⟨Z2232,Z6122,Z2232,Z2232⟩,⟨(R u124 Z3087 124),(R Z6778 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z7066,Z87⟩,⟨Z929,Z4492,(R Z7779 u108 108),Z929⟩,⟨(R u93 Z1534 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u102 Z282 102),Z3708,(R Z7342 u64 64),(R u102 Z282 102)⟩,⟨Z1108,Z4930,Z1108,Z1108⟩,⟨(R Z1788 u39 39),Z5666,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6460,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z488,Z3885,(R (R Z7450 u16 16) u80 80),Z488⟩,⟨Z1254,Z5092,Z1254,Z1254⟩,⟨(R u102 Z1976 102),Z5996,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2921 113),(R Z6604 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4234,Z7601,(R Z586 u16 16)⟩,⟨Z1419,Z5240,Z1419,Z1419⟩,⟨Z2253,(R Z6168 u64 64),Z2253,Z2253⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6818,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R Z7130 u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z972 84),(R (R Z4557 u39 39) u103 103),(R (R Z7826 u64 64) u108 108),(R u84 Z972 84)⟩,⟨(R u93 Z1583 93),Z5527,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3758,Z7384,(R (R Z323 u8 8) u39 39)⟩,⟨Z1142,(R (R Z4971 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1823,(R (R Z5725 u39 39) u103 103),Z1823,Z1823⟩,⟨Z2681,Z6496,Z2681,Z2681⟩⟩,⟨⟨Z507,Z4078,(R (R (R Z7467 u16 16) u64 64) u80 80),Z507⟩,⟨Z1322,(R (R Z5119 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2139,Z6030,Z2139,Z2139⟩,⟨(R u124 Z2988 124),(R Z6644 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4345,(R Z7645 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),Z5271,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6214,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z6845,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3314 u120 120) u126 126),Z6851,(R u1 Z4 1)⟩,⟨(R Z694 u16 16),Z4370,Z7656,(R Z694 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5291 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2321 109),Z6228,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z139,Z3527,(R (R Z7173 u16 16) u80 80),Z139⟩,⟨(R u84 Z1017 84),Z4563,Z7843,(R u84 Z1017 84)⟩,⟨(R u93 Z1594 93),Z5536,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6362,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3765,(R (R Z7399 u16 16) u80 80),(R u72 Z334 72)⟩,⟨Z1147,(R (R Z4983 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1828,Z5733,Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R Z6508 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,(R (R Z4090 u39 39) u103 103),(R (R (R Z7472 u16 16) u80 80) u108 108),Z512⟩,⟨Z1330,Z5131,Z1330,Z1330⟩,⟨Z2157,Z6046,Z2157,Z2157⟩,⟨Z3012,Z6656,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R Z6880 u64 64),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4428,Z7703,(R Z772 u80 80)⟩,⟨(R u93 Z1489 93),Z5431,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6270,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3585,(R Z7231 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z1033 84),(R (R Z4647 u39 39) u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1656 u80 80),Z5580,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),Z6402,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z402 72),Z3829,(R (R Z7421 u16 16) u80 80),(R u72 Z402 72)⟩,⟨Z1181,Z5014,Z1181,Z1181⟩,⟨Z1851,(R (R Z5827 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u56 Z2796 56),Z6548,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z546,Z4142,Z7501,Z546⟩,⟨Z1360,(R (R Z5171 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2191,Z6088,Z2191,Z2191⟩,⟨(R u124 Z3035 124),(R Z6706 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z61,Z3417,(R Z6975 u108 108),Z61⟩,⟨(R Z906 u20 20),Z4474,(R Z7750 u108 108),(R Z906 u20 20)⟩,⟨(R u29 Z1505 29),Z5457,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3639,(R (R (R Z7306 u16 16) u64 64) u80 80),Z247⟩,⟨(R u93 Z1070 93),Z4914,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u38 38),(R (R Z5631 u39 39) u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z466,Z3874,(R (R Z7438 u16 16) u80 80),Z466⟩,⟨(R u56 Z1216 56),Z5062,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z1961 102),(R (R Z5972 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2852 56),Z6580,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z565,Z4206,(R Z7550 u108 108),Z565⟩,⟨Z1400,Z5221,Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z6138,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R (R Z7077 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z955,Z4515,(R Z7790 u64 64),Z955⟩,⟨(R u29 Z1556 29),Z5498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3722,Z7351,(R u72 Z287 72)⟩,⟨Z1119,Z4953,Z1119,Z1119⟩,⟨Z1811,(R (R Z5686 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2615 113),Z6472,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z496,Z4051,(R (R Z7455 u16 16) u80 80),Z496⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6008,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨Z2942,Z6614,Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),Z4317,(R Z7615 u108 108),(R Z612 u80 80)⟩,⟨(R u84 Z1441 84),Z5251,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2267 u60 60),Z6188,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6823,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3320,(R Z6856 u108 108),(R u1 Z11 1)⟩,⟨(R Z719 u80 80),Z4382,(R Z7668 u108 108),(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),Z5298,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6242,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3536,(R (R Z7191 u16 16) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1021 84),Z4569,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1628 u64 64),Z5545,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),(R Z6374 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3773,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u72 Z380 72)⟩,⟨Z1155,(R (R Z4994 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1832,Z5746,Z1832,Z1832⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6520,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z524,Z4095,(R (R (R Z7478 u16 16) u64 64) u80 80),Z524⟩,⟨Z1347,(R (R Z5140 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2170,Z6054,Z2170,Z2170⟩,⟨(R Z3021 u60 60),Z6664,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z6921,(R u65 Z34 65)⟩,⟨Z830,(R (R Z4438 u39 39) u103 103),(R Z7716 u108 108),Z830⟩,⟨(R u93 Z1493 93),Z5436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6280,Z2382,Z2382⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3595,(R Z7291 u64 64),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1037 84),Z4654,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5591,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3845,(R (R Z7426 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1192,(R (R Z5030 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1860,Z5846,Z1860,Z1860⟩,⟨(R (R Z2834 u103 103) u120 120),Z6556,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z551,(R (R Z4158 u39 39) u103 103),Z7517,Z551⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨Z2199,(R Z6100 u64 64),Z2199,Z2199⟩,⟨Z3044,(R (R Z6749 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R Z7017 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z922 84),(R (R Z4482 u39 39) u103 103),(R Z7765 u64 64),(R u84 Z922 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5465 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2457 u16 16),(R (R Z6310 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3647,Z7320,(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1755 102),Z5642,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3878,(R (R Z7442 u16 16) u80 80),Z475⟩,⟨(R u84 Z1232 84),Z5067,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u102 Z1967 102),Z5980,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6588,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z573,Z4215,Z7567,Z573⟩,⟨Z1409,Z5228,Z1409,Z1409⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R Z7088 u108 108),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),(R (R Z4523 u39 39) u103 103),(R Z7799 u108 108),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),Z5515,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2500 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3732,Z7366,(R u102 Z291 102)⟩,⟨Z1133,(R (R Z4958 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1815,Z5693,Z1815,Z1815⟩,⟨Z2628,Z6480,Z2628,Z2628⟩⟩,⟨⟨Z500,Z4063,(R (R Z7459 u16 16) u80 80),Z500⟩,⟨Z1304,Z5105,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6016,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2964 62),(R Z6626 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4325,Z7633,(R (R Z616 u80 80) u108 108)⟩,⟨Z1445,(R (R Z5260 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2301 45),Z6198,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3244,(R Z6832 u108 108),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z6864 u108 108),(R u65 Z19 65)⟩,⟨Z724,(R (R Z4392 u39 39) u103 103),(R (R Z7672 u64 64) u108 108),Z724⟩,⟨(R u29 Z1475 29),Z5419,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),Z6252,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3566,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u72 Z172 72)⟩,⟨(R u84 Z1025 84),(R (R Z4623 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5560 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3793,(R (R Z7409 u16 16) u80 80),(R u72 Z386 72)⟩,⟨Z1164,Z5001,Z1164,Z1164⟩,⟨Z1836,(R (R Z5767 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u62 Z2752 62),(R Z6530 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z531,Z4117,(R (R (R Z7482 u16 16) u64 64) u80 80),Z531⟩,⟨Z1352,Z5147,Z1352,Z1352⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨(R u124 Z3026 124),Z6678,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4446,Z7737,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5443,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z6290 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R (R Z7297 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u84 Z1041 84),Z4691,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6420,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3852,(R (R Z7430 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1197,Z5037,Z1197,Z1197⟩,⟨(R Z1869 u108 108),Z5946,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6564,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z557,Z4163,(R Z7530 u64 64),Z557⟩,⟨Z1378,Z5209,Z1378,Z1378⟩,⟨Z2211,Z6116,Z2211,Z2211⟩,⟨(R u124 Z3082 124),Z6770,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R Z7035 u64 64),(R u65 Z69 65)⟩,⟨Z926,Z4487,(R Z7775 u64 64),Z926⟩,⟨(R u93 Z1529 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z3665,(R Z7336 u108 108),(R u72 Z276 72)⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨Z1785,Z5658,Z1785,Z1785⟩,⟨Z2600,Z6454,Z2600,Z2600⟩⟩,⟨⟨Z481,Z3882,(R (R (R Z7446 u16 16) u80 80) u108 108),Z481⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5089,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u102 Z1973 102),Z5990,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6596,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z580,Z4226,(R Z7581 u108 108),Z580⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨Z2247,Z6162,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6809,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7106 u64 64),(R u65 Z116 65)⟩,⟨(R u84 Z969 84),Z4531,(R Z7819 u108 108),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z314,Z3739,(R Z7376 u64 64),Z314⟩,⟨Z1139,Z4965,Z1139,Z1139⟩,⟨Z1820,Z5710,Z1820,Z1820⟩,⟨(R u124 Z2668 124),(R Z6489 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z504,Z4074,(R (R Z7463 u16 16) u80 80),Z504⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z6024,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2976 124),(R Z6636 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4338 u39 39) u103 103),Z7641,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1449 124),Z5267,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2313 109),(R Z6206 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,Z6842,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,Z6870,(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4422,(R Z7684 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z5424,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6260,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z176,Z3578,(R (R Z7199 u16 16) u80 80),Z176⟩,⟨(R u84 Z1029 84),(R (R Z4630 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1650,Z5567,Z1650,Z1650⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3800,(R (R Z7415 u16 16) u80 80),(R u72 Z395 72)⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨Z1845,(R (R Z5817 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2787,Z6540,Z2787,Z2787⟩⟩,⟨⟨Z542,Z4123,(R (R Z7486 u16 16) u80 80),Z542⟩,⟨Z1356,Z5156,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6078,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3031 124),Z6694,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,Z6948,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4466,Z7742,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z5449,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R (R Z7301 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),Z4909,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1712,Z5616,Z1712,Z1712⟩,⟨Z2574,Z6428,Z2574,Z2574⟩⟩,⟨⟨Z455,Z3861,(R (R Z7434 u16 16) u80 80),Z455⟩,⟨Z1201,Z5050,Z1201,Z1201⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5962,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 Z2844 56),Z6572,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z561,Z4194,(R Z7546 u108 108),Z561⟩,⟨Z1386,(R (R Z5214 u39 39) u103 103),Z1386,Z1386⟩,⟨Z2233,Z6126,Z2233,Z2233⟩,⟨(R u124 Z3089 124),(R (R Z6781 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R Z7067 u64 64),Z88⟩,⟨Z934,Z4493,(R (R Z7781 u64 64) u108 108),Z934⟩,⟨(R Z1552 u126 126),Z5488,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u102 Z283 102),Z3710,Z7344,(R u102 Z283 102)⟩,⟨Z1111,Z4931,Z1111,Z1111⟩,⟨Z1789,Z5667,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6462,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,Z3886,(R (R Z7451 u16 16) u80 80),Z489⟩,⟨(R u29 Z1255 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6606,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4250,(R Z7604 u64 64),(R Z588 u16 16)⟩,⟨Z1425,Z5241,Z1425,Z1425⟩,⟨Z2255,(R (R Z6174 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6819,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R Z7136 u64 64),(R u65 Z127 65)⟩,⟨Z979,(R (R Z4558 u39 39) u103 103),(R Z7828 u108 108),Z979⟩,⟨(R u93 Z1590 93),Z5531,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3759,(R Z7387 u64 64),(R u72 Z328 72)⟩,⟨Z1143,Z4972,Z1143,Z1143⟩,⟨Z1824,(R (R Z5726 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6498,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,Z4079,(R (R (R Z7468 u16 16) u80 80) u108 108),Z508⟩,⟨Z1323,Z5120,Z1323,Z1323⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨Z2992,(R Z6648 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,Z7646,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1453 84),Z5276,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2317 109),Z6216,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3296 124),(R Z6847 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z6852,(R u1 Z5 1)⟩,⟨(R Z695 u16 16),Z4374,Z7658,(R Z695 u16 16)⟩,⟨(R u124 Z1458 124),Z5292,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2322 109),(R Z6232 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z141,Z3528,Z7176,Z141⟩,⟨(R u84 Z1018 84),Z4564,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1595 93),Z5537,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6364,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3767,(R (R Z7400 u16 16) u80 80),Z340⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨Z1829,Z5737,Z1829,Z1829⟩,⟨(R u113 Z2720 113),Z6512,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z518,(R (R Z4091 u39 39) u103 103),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z518⟩,⟨Z1341,Z5132,Z1341,Z1341⟩,⟨Z2158,Z6048,Z2158,Z2158⟩,⟨Z3016,Z6658,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R Z6882 u64 64),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4430,(R Z7705 u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6272,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z182,Z3589,(R Z7271 u64 64),Z182⟩,⟨(R u84 Z1034 84),(R (R Z4648 u39 39) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1657 u80 80),Z5587,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),Z6404,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3830,(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1183,Z5015,Z1183,Z1183⟩,⟨Z1854,(R (R Z5831 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2802,Z6550,Z2802,Z2802⟩⟩,⟨⟨Z547,Z4143,(R Z7505 u108 108),Z547⟩,⟨Z1362,Z5172,Z1362,Z1362⟩,⟨Z2193,Z6092,Z2193,Z2193⟩,⟨Z3037,(R Z6708 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R Z6981 u64 64),(R u65 Z62 65)⟩,⟨(R Z907 u20 20),Z4475,(R Z7751 u108 108),(R Z907 u20 20)⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2433 u103 103),(R (R Z6306 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z255,Z3641,Z7307,Z255⟩,⟨(R u93 Z1076 93),Z4915,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1749 102),Z5633,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2579 49),Z6438,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z470,Z3875,(R (R Z7439 u16 16) u80 80),Z470⟩,⟨(R u84 Z1228 84),Z5063,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u102 Z1962 102),Z5974,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2853 56),Z6582,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z567,Z4207,(R (R Z7551 u64 64) u108 108),Z567⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R Z6142 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3100 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3467,(R (R Z7078 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),Z4516,(R Z7793 u64 64),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2494 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3724,(R Z7352 u64 64),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1121,Z4954,Z1121,Z1121⟩,⟨(R Z1812 u103 103),Z5687,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2616 113),Z6474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z497,Z4054,(R (R Z7456 u16 16) u80 80),Z497⟩,⟨(R u93 Z1292 93),Z5102,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2074 72),Z6010,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2946,Z6616,Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4318,(R Z7616 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1442,Z5253,Z1442,Z1442⟩,⟨(R Z2268 u60 60),Z6192,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6828 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3321,Z6857,(R u1 Z14 1)⟩,⟨(R Z720 u80 80),Z4383,(R Z7669 u108 108),(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),Z5302,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6244,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3540,(R (R Z7192 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1022 84),Z4587,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5546,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6376 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3774,(R (R Z7405 u16 16) u80 80),(R u72 Z382 72)⟩,⟨Z1158,Z4995,Z1158,Z1158⟩,⟨Z1833,(R (R Z5761 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u62 Z2743 62),Z6524,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z525,Z4098,(R (R Z7479 u16 16) u80 80),Z525⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z6666,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z6931 u64 64),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4439 u39 39) u103 103),Z7723,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5437,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6282,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3596,(R (R Z7293 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),Z4670,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5593,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6414,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u1 Z414 1)⟩,⟨Z1193,(R (R Z5031 u39 39) u103 103),Z1193,Z1193⟩,⟨(R Z1865 u108 108),Z5856,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2835 u120 120),Z6558,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z554,(R (R Z4159 u39 39) u103 103),Z7520,Z554⟩,⟨Z1370,Z5182,Z1370,Z1370⟩,⟨Z2205,Z6108,Z2205,Z2205⟩,⟨Z3051,(R Z6763 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,(R (R Z7021 u64 64) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),(R (R Z4483 u39 39) u103 103),(R Z7767 u64 64),(R u84 Z923 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5466,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3649,Z7323,(R (R Z271 u8 8) u38 38)⟩,⟨(R u93 Z1088 93),Z4923,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1756 102),Z5646,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2589 49),(R Z6446 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3879,(R (R (R Z7443 u16 16) u64 64) u80 80),Z476⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5068,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u102 Z1969 102),Z5984,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6590,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z574,(R (R Z4222 u39 39) u103 103),(R Z7571 u108 108),Z574⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨Z2243,Z6152,Z2243,Z2243⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z7096,(R u1 Z103 1)⟩,⟨Z962,(R (R Z4524 u39 39) u103 103),(R (R Z7802 u64 64) u108 108),Z962⟩,⟨(R u29 Z1567 29),Z5516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3733,(R Z7369 u64 64),(R u102 Z292 102)⟩,⟨Z1134,Z4959,Z1134,Z1134⟩,⟨(R Z1817 u103 103),Z5697,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6484,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z501,Z4066,(R (R (R Z7460 u16 16) u64 64) u80 80),Z501⟩,⟨Z1307,(R (R Z5107 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6018,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2965 62),(R Z6628 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4326,Z7634,(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5261,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),Z6200,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3245,(R Z6838 u64 64),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R Z6865 u108 108),(R u65 Z20 65)⟩,⟨Z742,Z4401,(R Z7677 u64 64),Z742⟩,⟨(R u29 Z1477 29),Z5420,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6254,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3572,(R (R Z7196 u16 16) u80 80),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 Z1026 84),(R (R Z4624 u39 39) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1639,(R (R Z5561 u39 39) u103 103),Z1639,Z1639⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3794,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u72 Z389 72)⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨Z1837,Z5768,Z1837,Z1837⟩,⟨(R u102 Z2770 102),Z6534,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z536,Z4118,(R (R Z7483 u16 16) u80 80),Z536⟩,⟨Z1353,(R (R Z5149 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6070,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),Z6680,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R (R Z6941 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4447,Z7738,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z6292 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R (R Z7298 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1042,Z4706,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6422 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R (R Z7431 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1198,Z5041,Z1198,Z1198⟩,⟨(R Z1870 u108 108),Z5954,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2839 u103 103),(R Z6566 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z558,Z4167,(R Z7532 u108 108),Z558⟩,⟨Z1380,Z5210,Z1380,Z1380⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨(R u124 Z3083 124),Z6771,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z7055,(R u65 Z70 65)⟩,⟨Z927,Z4490,(R Z7776 u108 108),Z927⟩,⟨(R u93 Z1531 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R (R Z6318 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3670,Z7338,(R u102 (R u72 Z277 72) 102)⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨(R Z1786 u39 39),Z5662,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z6456,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,Z3883,(R (R Z7447 u16 16) u80 80),Z483⟩,⟨(R u72 Z1241 72),Z5090,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u102 Z1974 102),Z5992,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2895 49),(R Z6600 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,Z4227,(R Z7590 u108 108),Z581⟩,⟨Z1414,Z5237,Z1414,Z1414⟩,⟨Z2249,Z6164,Z2249,Z2249⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6814,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R Z7111 u108 108),(R u65 Z118 65)⟩,⟨(R u84 Z970 84),Z4550,(R Z7823 u108 108),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z317,Z3741,(R Z7379 u108 108),Z317⟩,⟨Z1140,Z4968,Z1140,Z1140⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6490 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z505,Z4075,(R (R Z7464 u16 16) u80 80),Z505⟩,⟨Z1317,Z5114,Z1317,Z1317⟩,⟨Z2133,(R Z6026 u64 64),Z2133,Z2133⟩,⟨(R u124 Z2986 124),(R Z6637 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4340 u39 39) u103 103),Z7643,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),(R (R Z5269 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),(R Z6208 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z6843,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R Z6873 u64 64),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4425,(R Z7690 u108 108),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5425,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6262,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u72 Z178 72),Z3579,(R (R Z7200 u16 16) u80 80),(R u72 Z178 72)⟩,⟨(R u84 Z1030 84),(R (R Z4631 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1653 u80 80),Z5571,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),Z6396,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z398 72),Z3823,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u72 Z398 72)⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨Z1847,(R (R Z5818 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u56 Z2791 56),(R Z6542 u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z543,Z4130,(R (R (R Z7488 u16 16) u64 64) u80 80),Z543⟩,⟨Z1357,(R (R Z5165 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2187,Z6082,Z2187,Z2187⟩,⟨(R u124 Z3032 124),Z6696,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3408,(R Z6952 u108 108),(R u1 Z43 1)⟩,⟨Z883,Z4467,(R Z7747 u64 64),Z883⟩,⟨(R u29 Z1502 29),Z5453,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R (R Z7302 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1056 29),Z4910,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1733 u38 38),(R (R Z5625 u39 39) u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2575,Z6430,Z2575,Z2575⟩⟩,⟨⟨Z459,Z3866,(R (R Z7435 u16 16) u80 80),Z459⟩,⟨Z1203,Z5058,Z1203,Z1203⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5964,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 Z2846 56),(R Z6574 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z562,Z4198,(R Z7547 u108 108),Z562⟩,⟨Z1394,Z5215,Z1394,Z1394⟩,⟨Z2234,Z6130,Z2234,Z2234⟩,⟨(R u124 Z3091 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R (R Z7068 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z936,Z4494,Z7783,Z936⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6326 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z284 72),Z3716,Z7345,(R u72 Z284 72)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R Z1791 u39 39),Z5671,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z6464,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z491,Z3923,(R (R (R Z7452 u16 16) u64 64) u80 80),Z491⟩,⟨Z1278,Z5095,Z1278,Z1278⟩,⟨(R u56 Z2047 56),Z6000,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2928 113),Z6608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z4251,(R Z7611 u64 64),Z593⟩,⟨(R (R Z1437 u20 20) u60 60),Z5242,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2257,Z6180,Z2257,Z2257⟩,⟨Z3211,Z6820,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R Z7154 u108 108),(R u65 Z128 65)⟩,⟨Z980,(R (R Z4559 u39 39) u103 103),(R (R Z7829 u64 64) u108 108),Z980⟩,⟨(R u93 Z1591 93),Z5532,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6356,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3762,(R Z7391 u64 64),(R u72 Z329 72)⟩,⟨Z1144,Z4973,Z1144,Z1144⟩,⟨Z1825,(R (R Z5727 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4082,(R (R (R Z7469 u16 16) u80 80) u108 108),Z509⟩,⟨Z1325,Z5122,Z1325,Z1325⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R Z2997 u126 126),(R (R Z6650 u64 64) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z671,Z4349,Z7648,Z671⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5285 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2318 109),Z6220,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3297 124),Z6848,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z6853,(R u1 Z7 1)⟩,⟨Z696,Z4378,(R Z7659 u64 64),Z696⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5293,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2323 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3531,(R (R Z7188 u16 16) u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1019 84),Z4567,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3769,(R (R Z7402 u16 16) u80 80),Z343⟩,⟨Z1149,Z4986,Z1149,Z1149⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨Z2731,Z6516,Z2731,Z2731⟩⟩,⟨⟨Z519,(R (R Z4092 u39 39) u103 103),(R (R Z7475 u16 16) u80 80),Z519⟩,⟨Z1342,Z5133,Z1342,Z1342⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R Z6894 u108 108),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),Z4431,(R Z7713 u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1491 93),Z5433,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6276,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3591,(R (R Z7277 u64 64) u108 108),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u84 Z1035 84),Z4650,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1658 u80 80),Z5588,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3842,(R (R Z7423 u16 16) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1184,Z5020,Z1184,Z1184⟩,⟨Z1856,Z5838,Z1856,Z1856⟩,⟨Z2828,Z6552,Z2828,Z2828⟩⟩,⟨⟨Z548,Z4146,(R Z7515 u108 108),Z548⟩,⟨Z1365,Z5173,Z1365,Z1365⟩,⟨Z2197,Z6094,Z2197,Z2197⟩,⟨Z3038,(R Z6730 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,Z6987,(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4476,(R (R Z7753 u64 64) u108 108),(R u84 Z920 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5459,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2435,(R (R Z6308 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z264,Z3642,Z7309,Z264⟩,⟨(R u93 Z1077 93),Z4916,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1751 102),Z5637,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2586 49),Z6440,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z471,Z3876,(R (R Z7440 u16 16) u80 80),Z471⟩,⟨Z1229,(R (R Z5065 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u102 Z1963 102),Z5976,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2856 56),Z6584,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z568,Z4210,Z7552,Z568⟩,⟨Z1407,Z5225,Z1407,Z1407⟩,⟨(R Z2239 u108 108),(R Z6144 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R (R Z7080 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),(R (R Z4521 u39 39) u103 103),(R Z7795 u64 64),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3726,(R Z7361 u64 64),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1124,Z4955,Z1124,Z1124⟩,⟨(R Z1813 u103 103),Z5688,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z498,Z4055,(R (R Z7457 u16 16) u80 80),Z498⟩,⟨(R u93 Z1293 93),Z5103,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6012,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2952 62),Z6620,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4321,(R (R Z7617 u64 64) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),Z5257,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),Z6194,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3237 u61 61),Z6830,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3323,(R Z6862 u64 64),(R u1 Z16 1)⟩,⟨(R Z721 u80 80),Z4384,(R Z7670 u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5306,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6246,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3559,(R (R Z7193 u16 16) u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1023 84),Z4588,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5550,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6378,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3786,(R (R Z7406 u16 16) u80 80),(R u72 Z383 72)⟩,⟨Z1160,Z4996,Z1160,Z1160⟩,⟨Z1834,(R (R Z5762 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6526,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z529,Z4099,(R (R Z7480 u16 16) u80 80),Z529⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨(R Z3023 u60 60),Z6668,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R (R Z6932 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4442,(R Z7729 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6284,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z194,Z3613,(R (R Z7295 u16 16) u80 80),Z194⟩,⟨(R u84 Z1039 84),Z4671,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5600 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6416,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3848,(R (R Z7428 u16 16) u80 80),Z429⟩,⟨Z1195,(R (R Z5035 u39 39) u103 103),Z1195,Z1195⟩,⟨(R Z1866 u108 108),Z5938,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6560,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z555,(R (R Z4160 u39 39) u103 103),(R Z7521 u64 64),Z555⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨Z2209,(R (R Z6110 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3079 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R Z7026 u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),(R (R Z4484 u39 39) u103 103),(R Z7769 u108 108),(R u84 Z924 84)⟩,⟨(R u93 Z1527 93),Z5467,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6313 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3651,Z7332,(R (R Z273 u8 8) u38 38)⟩,⟨Z1091,Z4924,Z1091,Z1091⟩,⟨Z1762,(R (R Z5655 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z477,Z3880,(R (R Z7444 u16 16) u80 80),Z477⟩,⟨(R u72 Z1235 72),Z5072,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u102 Z1971 102),Z5986,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6592,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z575,(R (R Z4223 u39 39) u103 103),Z7576,Z575⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨Z2244,Z6154,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R Z7100 u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z967 84),Z4525,(R Z7814 u64 64),(R u84 Z967 84)⟩,⟨(R u29 Z1568 29),Z5521,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2504 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3735,(R Z7370 u108 108),(R u102 Z293 102)⟩,⟨Z1135,Z4960,Z1135,Z1135⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u124 Z2662 124),Z6486,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z4070,(R (R (R Z7461 u16 16) u80 80) u108 108),Z502⟩,⟨Z1309,Z5108,Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R Z6630 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4327,(R Z7636 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1447 84),Z5262,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2305 45),Z6202,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3246,Z6840,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R Z6866 u108 108),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),Z4402,Z7678,(R Z745 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5421,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6256,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3574,(R (R Z7197 u16 16) u80 80),(R u72 Z174 72)⟩,⟨(R u84 Z1027 84),(R (R Z4627 u39 39) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1641,(R (R Z5565 u39 39) u103 103),Z1641,Z1641⟩,⟨(R u49 Z2525 49),Z6388,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z391 72),Z3797,(R (R Z7411 u16 16) u80 80),(R u72 Z391 72)⟩,⟨Z1170,(R (R Z5004 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1838,Z5773,Z1838,Z1838⟩,⟨(R u102 Z2779 102),Z6536,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z539,Z4119,(R (R Z7484 u16 16) u80 80),Z539⟩,⟨Z1354,Z5151,Z1354,Z1354⟩,⟨(R Z2184 u108 108),(R Z6074 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3029 124),(R Z6688 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,(R (R Z6944 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4449,(R Z7740 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5447,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R (R Z7299 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),Z4904,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5609 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6424 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R (R Z7432 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1199,Z5042,Z1199,Z1199⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u56 Z2841 56),(R Z6568 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z559,Z4186,Z7533,Z559⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2215,Z6120,Z2215,Z2215⟩,⟨(R u124 Z3085 124),(R Z6772 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7057,(R u65 Z71 65)⟩,⟨Z928,Z4491,(R Z7777 u108 108),Z928⟩,⟨(R u93 Z1532 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2475,Z2475⟩⟩,⟨⟨Z281,Z3707,Z7341,Z281⟩,⟨Z1107,(R (R Z4929 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z1787 u39 39),(R (R Z5664 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),Z6458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z486,Z3884,(R (R Z7449 u16 16) u80 80),Z486⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5091,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u102 Z1975 102),Z5994,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2902 49),(R Z6602 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z585,Z4231,(R Z7596 u64 64),Z585⟩,⟨Z1416,(R (R Z5239 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2251,(R Z6166 u64 64),Z2251,Z2251⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6817 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,Z7126,(R u65 Z125 65)⟩,⟨(R u84 Z971 84),Z4551,(R Z7824 u108 108),(R u84 Z971 84)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3756,(R (R Z7382 u64 64) u108 108),(R Z321 u8 8)⟩,⟨Z1141,Z4969,Z1141,Z1141⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6494,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z506,Z4077,(R (R Z7466 u16 16) u80 80),Z506⟩,⟨Z1321,Z5116,Z1321,Z1321⟩,⟨Z2136,(R Z6028 u64 64),Z2136,Z2136⟩,⟨(R u124 Z2987 124),(R Z6640 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4343,Z7644,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z5270,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z6844,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z6874,(R u65 Z25 65)⟩,⟨Z750,Z4426,(R Z7696 u64 64),Z750⟩,⟨(R u93 Z1487 93),Z5426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R Z6266 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3581,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1031 84),(R (R Z4632 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1654,Z5572,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z6398 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3826,(R (R Z7418 u16 16) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1175,Z5011,Z1175,Z1175⟩,⟨Z1848,(R (R Z5822 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u56 Z2792 56),(R Z6544 u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z544,Z4134,(R Z7494 u108 108),Z544⟩,⟨Z1358,(R (R Z5166 u39 39) u103 103),Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6084,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6700 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R Z6958 u64 64),(R u1 Z44 1)⟩,⟨(R Z904 u20 20),Z4470,(R Z7748 u108 108),(R Z904 u20 20)⟩,⟨(R u29 Z1503 29),Z5454,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R (R Z6301 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R (R Z7303 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),Z4911,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1735 u38 38),(R (R Z5626 u39 39) u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2576 49),Z6432,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z460,Z3868,(R (R Z7436 u16 16) u80 80),Z460⟩,⟨(R u56 Z1205 56),Z5059,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1951 102),Z5968,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 Z2847 56),(R Z6576 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z563,Z4202,(R Z7548 u108 108),Z563⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨(R u124 Z3093 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,(R (R Z7069 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z953,Z4510,(R Z7786 u64 64),Z953⟩,⟨(R u29 Z1554 29),Z5493,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6328 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z285 72),Z3718,(R Z7346 u108 108),(R u72 Z285 72)⟩,⟨Z1117,Z4936,Z1117,Z1117⟩,⟨Z1799,(R (R Z5680 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R Z6468 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z492,(R (R Z3943 u39 39) u103 103),(R (R Z7453 u16 16) u80 80),Z492⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2067 102),(R Z6002 u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u113 Z2933 113),Z6610,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,Z4313,(R Z7613 u108 108),Z594⟩,⟨(R (R Z1438 u20 20) u60 60),Z5246,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2260,Z6182,Z2260,Z2260⟩,⟨(R (R Z3232 u61 61) u64 64),Z6821,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R (R Z7157 u64 64) u108 108),(R u65 Z129 65)⟩,⟨Z988,(R (R Z4560 u39 39) u103 103),(R (R Z7831 u64 64) u108 108),Z988⟩,⟨(R u93 Z1592 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3763,(R Z7394 u64 64),(R u72 Z331 72)⟩,⟨Z1145,Z4974,Z1145,Z1145⟩,⟨Z1826,(R (R Z5731 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2713 113),Z6504,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4083,(R (R (R Z7470 u16 16) u80 80) u108 108),Z510⟩,⟨Z1327,Z5127,Z1327,Z1327⟩,⟨Z2152,Z6038,Z2152,Z2152⟩,⟨Z2999,(R (R Z6652 u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z692 u16 16),Z4350,(R Z7653 u108 108),(R Z692 u16 16)⟩,⟨(R u124 Z1455 124),(R (R Z5286 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2319 109),Z6222,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,(R Z6849 u108 108),Z3300,Z3300⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38868 ok38868)
