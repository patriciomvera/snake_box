import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 7896125290236420390952) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 8265105231896812109908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 9076680864566774104072) (lf 17114718383) (lf 17114718383))) (node (node (lf 11342520455) (lf 107214463942708) (lf 11342520455) (lf 11342520455)) (node (lf 134702322573477) (lf 112161729380396) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 738675560569667598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 6125057700878335901710) (lf 2056427) (lf 2056427))) (node (node (lf 5704425491) (lf 1144030862041055299) (lf 5704425491) (lf 5704425491)) (node (lf 16980123837) (lf 9371954891426951331886) (lf 16980123837) (lf 16980123837)) (node (lf 8523604047) (lf 140748495216676) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 9076861016248450646038) (lf 3473693) (lf 3473693))) (node (node (lf 15033958558) (lf 112160789856286) (lf 15033958558) (lf 15033958558)) (node (lf 98530627489893313900199942) (lf 918839882334961728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 1130538760359821392) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 140753863868472) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 1008898686447255592) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674276) (lf 123156577386536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1130480481410842632) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 9076861008551869251592) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 918839882200670272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 9371954890327439704108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 140747891392526) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457101795695841518534718) (lf 7305793436785970806798) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575599) (lf 9371846808334429126708) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1130538757541249062) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 7674737337554715590692) (lf 3260711) (lf 3260711))) (node (node (lf 95119098552453) (lf 138549069316126) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 117660629778496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 1130538762238869612) (lf 1876169) (lf 1876169)) (node (lf 3178861) (lf 1071964470836396100) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074084997) (lf 918828892922937388) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 7527082324569524437036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 137997836812296) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 7674584201973245181964) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112161729912964) (lf 13422362691) (lf 112161729912964) (lf 112161729912964)) (node (lf 1405154423445291048) (lf 9297978763947629002798) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 7305793440084505690132) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488019) (lf 7527046288075924013086) (lf 100615985488019) (lf 100615985488019)) (node (lf 581699) (lf 9372080995515052818484) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 936839987327336486) (lf 3506497) (lf 3506497))) (node (node (lf 127005338443943) (lf 7527055300772736909352) (lf 127005338443943) (lf 127005338443943)) (node (lf 936859236700815496) (lf 116561655005256) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429720636300764741676) (lf 6124958618387998687240) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342711) (lf 9076861042636729712710) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4764917767) (lf 900827139535339566) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 7527136367765052981292) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1130511268005314572) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805995245751) (lf 9076689873965052117004) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5435940877) (lf 117653516173379) (lf 5435940877) (lf 5435940877)) (node (lf 2056371) (lf 8265060175009817395246) (lf 2056371) (lf 2056371)) (node (lf 1024093) (lf 747687708499165220) (lf 1024093) (lf 1024093)) (node (lf 3178761) (lf 82469278122006) (lf 3178761) (lf 3178761))) (node (node (lf 156134677839884) (lf 98966650126366) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111747322053) (lf 1008906378532208694) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 108862053744710) (lf 7852564549) (lf 7852564549)) (node (lf 3375437) (lf 9076861025044543668262) (lf 3375437) (lf 3375437))) (node (node (lf 2751782921) (lf 7896026211044618059816) (lf 2751782921) (lf 2751782921)) (node (lf 100344827885064449117683724) (lf 123158993305676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 747672308692598792) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539327) (lf 140753461166168) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711505823563816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9371864816135868874792) (lf 1417261) (lf 1417261)) (node (lf 61028331806795) (lf 138552693194836) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958125) (lf 9076689871766028861448) (lf 1958125) (lf 1958125))) (node (node (lf 13490266249) (lf 12080144436) (lf 13490266249) (lf 13490266249)) (node (lf 1098981675319574692) (lf 963864884029276204) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164759) (lf 137998239203342) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050138345532) (lf 7674584203072756809742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12147925139) (lf 1135024762163740739) (lf 12147925139) (lf 12147925139)) (node (lf 1135012671898681516) (lf 7896026217641687826484) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114603743) (lf 882796796832153638) (lf 17114603743) (lf 17114603743)) (node (lf 3408159) (lf 7674593222366639472676) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 1008893184392675358) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 9298077853035035983936) (lf 118210990497927) (lf 118210990497927)) (node (lf 1958119) (lf 129752774836312) (lf 1958119) (lf 1958119)) (node (lf 3318163) (lf 8707755023276515573828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 139649252048936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448841) (lf 1130493675550572552) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 7305550241306580729868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167489029) (lf 1008911880586788928) (lf 5167489029) (lf 5167489029)) (node (lf 135801968320663) (lf 7379508373079091216430) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 747682760227078164) (lf 761931) (lf 761931)) (node (lf 9445881521099733975230) (lf 891790797451083790) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044239291965458) (lf 6715371534432717832222) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819292319) (lf 954862082686828596) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 108862053597240) (lf 17248821457) (lf 17248821457)) (node (lf 3326251) (lf 1153030367264423972) (lf 3326251) (lf 3326251))) (node (node (lf 99517413499013) (lf 6641602578033813061672) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 138551351017536) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 1130538762373087342) (lf 7449976939) (lf 7449976939)) (node (lf 3342701) (lf 9076861041537218084932) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221601413) (lf 94563235029036) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 98967589650476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 7674593209172499939340) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5301985295) (lf 112155421147203) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751533025017898) (lf 7896071250339426730030) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 1130493676490096662) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 891794095985967124) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532423) (lf 94568603549726) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 138001863344196) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 7674728331454972461094) (lf 3195205) (lf 3195205))) (node (node (lf 127005875364007) (lf 8264925063722461151272) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214667) (lf 139651399532616) (lf 5302214667) (lf 5302214667)) (node (lf 15906726093) (lf 7674485120582419595272) (lf 15906726093) (lf 15906726093)) (node (lf 3375485) (lf 1062963868517204048) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208302727) (lf 107214061289518) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 85221547114508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 1153035863212032012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5435924489) (lf 1597518) (lf 5435924489) (lf 5435924489)) (node (lf 9224227824150015983770) (lf 1008901980485697582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1130511269615927332) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 882787996242837526) (lf 3326217) (lf 3326217))) (node (node (lf 1279072875734794252) (lf 100066161770526) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 125908377247941) (lf 9298113876334496874550) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269)) (node (lf 3359055) (lf 140750642249784) (lf 3359055) (lf 3359055))) (node (node (lf 31338833158153) (lf 7527136365566029725736) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 9372081008709192351820) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999)) (node (lf 878294296917508126) (lf 9076897092324469669996) (lf 878294296917508126) (lf 878294296917508126))))) (node (node (node (node (lf 1335429) (lf 819747502097350696) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 1134999473396236328) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 9371954913417183887446) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248936145) (lf 9002947931467330224136) (lf 17248936145) (lf 17248936145))) (node (node (lf 2885787659) (lf 900819991971561526) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675319459988) (lf 1144008871808450604) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 999917328870719638) (lf 891790799799894030) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131196) (lf 7305658328797149446158) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14295408773) (lf 1135030262339436640) (lf 14295408773) (lf 14295408773)) (node (lf 4362592287) (lf 864790089736650804) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 1130517866820010022) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 936838887815708708) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 1008911876090347584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 17181139032) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 1153030369411907652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 7527055302971760164908) (lf 7449468967) (lf 7449468967)) (node (lf 14027432137) (lf 137997836550152) (lf 14027432137) (lf 14027432137)) (node (lf 68727329300533) (lf 7674512144379207122956) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5167751181) (lf 13087801408) (lf 5167751181) (lf 5167751181)) (node (lf 1107986125593821334) (lf 98967723868206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 1130511268542185492) (lf 1827037) (lf 1827037)) (node (lf 141304359002337) (lf 9076734911060837531662) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12282159251) (lf 8264898036627138740254) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 10402594872) (lf 942181) (lf 942181)) (node (lf 3178809) (lf 9002947946860493013028) (lf 3178809) (lf 3178809))) (node (node (lf 8412526037914533249156) (lf 774711500119310376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514274869385) (lf 7896125307828606435400) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235)) (node (lf 3285391) (lf 8781587036667273412678) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 11543085091) (lf 1105927) (lf 1105927)) (node (lf 4362461225) (lf 819749695416352812) (lf 4362461225) (lf 4362461225)) (node (lf 48933972254741) (lf 698136016963354636) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 140746884055052) (lf 2023543) (lf 2023543))) (node (node (lf 783713206178758790) (lf 1008918479804039244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 7527172397661583638574) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 137998776074262) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1153035863748902932) (lf 3293443) (lf 3293443))) (node (node (lf 1237141) (lf 7084333437505344225310) (lf 1237141) (lf 1237141)) (node (lf 46734412161093) (lf 900819986267308086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 891803991590617126) (lf 3227975) (lf 3227975))) (node (node (lf 8486285992611741450374) (lf 7896017203845363302440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 1135019264605536332) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 7674521149379438624776) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473789) (lf 140751447720016) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13355835527) (lf 1008913530592428078) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1071941932861472780) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 9076861010750892507148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1204243) (lf 139651063988302) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 8265096203806836424750) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 137999715860516) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 891795195497594902) (lf 3195157) (lf 3195157))) (node (node (lf 1288081174635470870) (lf 7896071241543333707806) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412634141899923931268) (lf 9371954895824997842998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 140750776918086) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 140750776483896) (lf 3391829) (lf 3391829))) (node (node (lf 11342766217) (lf 105564391079976) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323589) (lf 14362001486) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 74772696727560) (lf 69826438291503) (lf 69826438291503)) (lf 878297595452440606)))) (node (node (node (node (lf 1335431) (lf 92369916117032) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 9371900844932887904296) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 139653010145376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753462198480) (lf 1071931485487562760) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 117659287601196) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1062934733740933134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 891790796243009550) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 9371810779537410097204) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 1130533259983028262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260709) (lf 7305793448880598712356) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 9371909846634584522782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 7896161332227578953792) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927)) (node (lf 3195235) (lf 9002947964452679057476) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 7674521151578461880332) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112159649513604) (lf 918844288233209928) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772813353) (lf 7527091332868290822190) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 137998642118676) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 1153052356020912142) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14429708439) (lf 6420241643651337650206) (lf 14429708439) (lf 14429708439)) (node (lf 17248559293) (lf 123157382692916) (lf 17248559293) (lf 17248559293)) (node (lf 1892581) (lf 138005084799032) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1107975676206186532) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 94569274638376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 13422411848) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7674476113383164837896) (lf 1941613) (lf 1941613)) (node (lf 3277173) (lf 1062958370959065158) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764803079) (lf 1135014320024813612) (lf 4764803079) (lf 4764803079)) (node (lf 532525) (lf 100067101294636) (lf 532525) (lf 532525)) (node (lf 102762974726248130400632852) (lf 1130493675819008012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 65427854778423) (lf 1153029266142167052) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 95668115988614) (lf 1144026463994478659) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1062934734277804054) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 738672808166719510) (lf 3482023) (lf 3482023))) (node (node (lf 10067542152) (lf 8264925058224903012382) (lf 10067542152) (lf 10067542152)) (node (lf 97926090784102505085681668) (lf 7896125297933001785398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 140750642700356) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 9002947947960004640806) (lf 3457353) (lf 3457353))) (node (node (lf 2751782949) (lf 7379517376979811090472) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 9298113888429124780108) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 7231862342004387381256) (lf 16980484301) (lf 16980484301)) (node (lf 3383707) (lf 1153052360450097232) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 13087653934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 918828887218683948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 140754333827084) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 7305586271203111387150) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 117659421818926) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1130534359360454692) (lf 6510338079) (lf 6510338079)) (node (lf 3326231) (lf 9076734915458884042774) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140077751713934) (lf 7896107270340352737310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 47834058006599) (lf 7527172407557188288576) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 1062963871671484496) (lf 15369543845) (lf 15369543845)) (node (lf 3211609) (lf 140751447654456) (lf 3211609) (lf 3211609))) (node (node (lf 90068884478223274941366282) (lf 7822320299542938452008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1144037459110920270) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 7305793433487435923464) (lf 17114718443) (lf 17114718443)) (lf 107212987547678))))) (node (node (node (node (node (lf 155653) (lf 1134993975838007326) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 8265060171711282511912) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 117661971955796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 1153029265873731592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490004103) (lf 1008913530995081268) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 747682759824424974) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 738668407972724750) (lf 2072701) (lf 2072701))) (node (node (lf 3556941829) (lf 14362632278) (lf 3556941829) (lf 3556941829)) (node (lf 12685058221) (lf 138550143057966) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 140754334023716) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 9076897045045469675542) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 9298077834343338311710) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 7822338327135587500096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 140751448268880) (lf 7986798663) (lf 7986798663)) (node (lf 3473755) (lf 140753998102584) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 1008913530189774888) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 9298167911833444024360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 698136016694919176) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 5534662810227242549260) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 918841539252813888) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054346977364) (lf 140754333843470) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 141304358953199) (lf 7674728318260832927758) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832446984199) (lf 1144052856904466556) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953575583) (lf 7896125296833490157620) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 140754334040102) (lf 17248821471) (lf 17248821471)) (node (lf 3309863) (lf 891802892078989348) (lf 3309863) (lf 3309863))) (node (node (lf 125905692598437) (lf 139648580960286) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852101) (lf 9371909865326282195008) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876137) (lf 140753327054956) (lf 1876137) (lf 1876137)) (node (lf 3195245) (lf 1098986069003272260) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221568645) (lf 918828887084392492) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 810742496161595436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 738667310608580620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 7527136368864564609070) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 1157564759124213952) (lf 7674728321559367811092) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 118208171532435) (lf 774706002561171486) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 936856485035114564) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 91265371144230) (lf 3522881) (lf 3522881))) (node (node (lf 100616656707719) (lf 783718699374067752) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 9371900862525073948744) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845393964) (lf 639585917635510280) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3449251) (lf 9076897071433748742214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 918829986596020270) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 864785691690139692) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 891797947766325260) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 936825694213242892) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 122889) (lf 117660831105102) (lf 122889) (lf 122889)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 1107967979624529942) (lf 3211529) (lf 3211529))) (node (node (lf 156136825323532) (lf 9297969747952281223198) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907840344261) (lf 12214452278) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 138001997561926) (lf 7852564517) (lf 7852564517)) (node (lf 3391821) (lf 891820483057057848) (lf 3391821) (lf 3391821))) (node (node (lf 31338833174537) (lf 8264961092519480180776) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 9371954907919625748556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 7231871349203642138632) (lf 130307497500845) (lf 130307497500845)) (node (lf 107214463729699) (lf 1108019656671527000) (lf 107214463729699) (lf 107214463729699))))) (node (node (node (node (lf 1106053) (lf 878296496611885096) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 963862685006020648) (lf 3020251173) (lf 3020251173)) (node (lf 61028331806791) (lf 139652204838996) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936173) (lf 1153030365385375752) (lf 17248936173) (lf 17248936173))) (node (node (lf 900812293645844612) (lf 1135006070465912884) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319574676) (lf 1008900880974069804) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804653068487) (lf 882790748645785614) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852565098911132447113276) (lf 738668410120208398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14295408787) (lf 15033720928) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130511269750145062) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 747687704002871332) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 10603839518) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 9371864829330008408128) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023655) (lf 138004547862616) (lf 2023655) (lf 2023655)) (node (lf 3375457) (lf 8781541999571487998020) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 1134999476013858856) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 6641611587432091074604) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 747682759421771784) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 7674485122781442850828) (lf 2007157) (lf 2007157))) (node (node (lf 368653) (lf 1008913531800387648) (lf 368653) (lf 368653)) (node (lf 855784546461073558) (lf 7527082325669036064814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778315) (lf 1130494775867523092) (lf 778315) (lf 778315)) (node (lf 9445881521099197104318) (lf 9076689875064563744782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10256777044238822162438) (lf 7084306415907579953182) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 963869282075787316) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 138001997414456) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 936838888352776228) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 7084324435803647606824) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 139650862661696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742795) (lf 140754334629998) (lf 7315742795) (lf 7315742795)) (node (lf 3211631) (lf 1153055658179723332) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074183301) (lf 107213927071788) (lf 11074183301) (lf 11074183301)) (node (lf 3154485289) (lf 9297969755648862617644) (lf 3154485289) (lf 3154485289)) (node (lf 46734814781461) (lf 1130538755527983112) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 8707610877302113878028) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 43433863667727) (lf 112163272900684) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 747682760361295894) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 1153030366190682132) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 9297933719155262193694) (lf 118209782210711) (lf 118209782210711)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062957274601717828) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 882796792335859750) (lf 3293509) (lf 3293509))) (node (node (lf 127005338427527) (lf 95668786282536) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291179273090748661770) (lf 9372081006510169096264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 639585919782993928) (lf 15906726061) (lf 15906726061)) (node (lf 3391869) (lf 1071971067906162768) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355786375) (lf 954858784151855150) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 137998105247756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050111280365782) (lf 1062926485121859596) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 663565) (lf 138546787237955) (lf 663565) (lf 663565)) (node (lf 1548349) (lf 11677581358) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1130512369127571492) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 9076680872263355498518) (lf 3375377) (lf 3375377))) (node (node (lf 1302559) (lf 9297978755151535980574) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876165) (lf 1130537660177088582) (lf 1876165) (lf 1876165)) (node (lf 3408207) (lf 936857579513495608) (lf 3408207) (lf 3408207))) (node (node (lf 3825541129) (lf 864783492666884136) (lf 3825541129) (lf 3825541129)) (node (lf 114912724082829) (lf 14227767374) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 882780298319167496) (lf 69826438324303) (lf 69826438324303)) (node (lf 774708756708950046) (lf 1153056760375722092) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 1597573) (lf 878307491728326696) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 1144006672785195048) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 138552827412566) (lf 61028197523471) (lf 61028197523471)) (node (lf 2105581) (lf 9076734907762302648328) (lf 2105581) (lf 2105581))) (node (node (lf 5033287691) (lf 900827140072210486) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1130512367651176462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345000124) (lf 7674593210272011567118) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14295670933) (lf 1135030264486920288) (lf 14295670933) (lf 14295670933)) (node (lf 8523358271) (lf 7896071253637961613364) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 91269867700262) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 90165859516452) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 9298113863140357341214) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 12885540928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 17180876888) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 936856480538820676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 878297596391964716) (lf 2483134469) (lf 2483134469)) (node (lf 7449468943) (lf 7822203208151649861676) (lf 7449468943) (lf 7449468943)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 8707529812508821061644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552835723) (lf 1135012667535679552) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220062870) (lf 9371756733043346669614) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643)) (node (lf 141304359002305) (lf 1153035863346249742) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14429642899) (lf 92369580261406) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 9371900851529957670964) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 16845045816) (lf 827459) (lf 827459)) (node (lf 3211577) (lf 9076734923155465437220) (lf 3211577) (lf 3211577))) (node (node (lf 8412526040113556504708) (lf 7822194198753371848744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 112163608428616) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 630578718380752904) (lf 15906726091) (lf 15906726091)) (node (lf 3309935) (lf 9002947965552190685254) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 385065) (lf 7822239236948668891180) (lf 385065) (lf 385065)) (node (lf 64327403610133) (lf 698139315498287116) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975260759) (lf 7305793435686459179020) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86871016292486) (lf 13690830915) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056381) (lf 900815588220796974) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130511268676403222) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 9076861015148939018260) (lf 3326211) (lf 3326211))) (node (node (lf 10134659209) (lf 7379481342685233922078) (lf 10134659209) (lf 10134659209)) (node (lf 42336097181701) (lf 7896107283534492270646) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 1153030367398641702) (lf 3260743) (lf 3260743))) (node (node (lf 8486322021408760414342) (lf 8264952085320225423400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 1144026463994495052) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484325) (lf 675614716802023432) (lf 16980484325) (lf 16980484325)) (node (lf 3506557) (lf 8781713142954398154832) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 900814488709169196) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254355) (lf 1130537656284774412) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050110474928310) (lf 6051198666989325418510) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1543675923) (lf 963886879429279828) (lf 1543675923) (lf 1543675923)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 1062939682415673380) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 9002902903167637831702) (lf 3277077) (lf 3277077))) (node (node (lf 1288081174635470862) (lf 105563719991326) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412670170696942895236) (lf 138550679928886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901)) (node (lf 3539285) (lf 114355115524152) (lf 3539285) (lf 3539285))) (node (node (lf 11342749833) (lf 9298023796645367906344) (lf 11342749833) (lf 11342749833)) (node (lf 114912724033677) (lf 1144031961552699470) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 1098953083654176776) (lf 69826438094895) (lf 69826438094895)) (lf 900827138461597726)))) (node (node (node (node (lf 1597575) (lf 107213658636328) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 8265105207707556298792) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 9372081019704308629600) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1098953083654438920) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 9371909854331165917228) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 1071941932995690510) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529118) (lf 936826793187803150) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30238650327059) (lf 16913031292) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341871) (lf 7896107282434980642868) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 1071947981182058534) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 7674728330355460833316) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 123155906297886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 116561118134336) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1099008061853302892) (lf 15503777959) (lf 15503777959)) (node (lf 3228003) (lf 9076734940747651481668) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4630814725) (lf 878307491996762156) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 9297942734051098345516) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 936833943771676680) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 675616915825278988) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828891447050372) (lf 109964249645128) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558569) (lf 819750794927980590) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 1062934734143586324) (lf 1827027) (lf 1827027)) (node (lf 17249050849) (lf 7674521155976508391444) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 6641602572536254922782) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922748) (lf 9371954894725486215220) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 138005219033144) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 140748494929956) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 9297933724652820332584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 1135017065582280776) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 630578720528236552) (lf 68726792478797) (lf 68726792478797)) (node (lf 3252619) (lf 1071965570348023878) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 1144021519279570988) (lf 1543626759) (lf 1543626759)) (node (lf 532521) (lf 9297978762848117375020) (lf 532521) (lf 532521)) (node (lf 134704470319301) (lf 747682759690207244) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 7674737324360576057356) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 783713206178758790) (lf 1144026468625399884) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 9371846805035894243374) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 1130534358420930582) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 140754334285892) (lf 7852630117) (lf 7852630117)) (node (lf 3195211) (lf 9076734924254977064998) (lf 3195211) (lf 3195211))) (node (node (lf 31338833174565) (lf 7527091329569755938856) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 9371900864724097204300) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 7674584199774221926408) (lf 16980484269) (lf 16980484269)) (node (lf 3408255) (lf 1153055658985029712) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 1135014320159031342) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 7822338316140471222316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 698139315632504846) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 7674521152677973508110) (lf 2072827) (lf 2072827))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024061) (lf 9371909855430677545006) (lf 1024061) (lf 1024061)) (node (lf 6376054863) (lf 1130537657895387172) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 1153035863883120662) (lf 3375389) (lf 3375389))) (node (node (lf 1581215) (lf 109961766567966) (lf 1581215) (lf 1581215)) (node (lf 43435608825863) (lf 900825483825446976) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892455) (lf 1130533262801600592) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 135247849783352) (lf 3277145) (lf 3277145))) (node (node (lf 11745468587) (lf 7896107275837910876200) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 16912449614) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 7674728314962298044424) (lf 16040943791) (lf 16040943791)) (lf 1008913529518686238))))) (node (node (node (node (node (lf 155655) (lf 1135014319085289502) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 112161460944936) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 7674737322161552801800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11342520453) (lf 12080021539) (lf 11342520453) (lf 11342520453)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1130494775464869902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 7231862345302922264590) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5704687637) (lf 14362001475) (lf 5704687637) (lf 5704687637)) (node (lf 16980091061) (lf 139649654702126) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 91269867438118) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 747687701855387684) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 9371864810638310735902) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 140751448006736) (lf 7986798631) (lf 7986798631)) (node (lf 3490139) (lf 7674737355146901635140) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 11274616867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 9371954888128416448552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223439) (lf 1130481580922486792) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 6051171644292049518604) (lf 16577880275) (lf 16577880275))) (node (node (lf 106507) (lf 105558351306816) (lf 106507) (lf 106507)) (node (lf 135801968418967) (lf 139649520484396) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549287205854937160) (lf 1130485979774369812) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445881521099734106334) (lf 882783598196326414) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256632915856606773254) (lf 6346436652957855711262) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 107762541953080) (lf 15101305041) (lf 15101305041)) (node (lf 3326247) (lf 8707755005684329529380) (lf 3326247) (lf 3326247))) (node (node (lf 99517145063557) (lf 9372080983420424912926) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1646761) (lf 140754334613612) (lf 1646761) (lf 1646761)) (node (lf 3244397) (lf 1107993268392230980) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10000375941) (lf 918841537910636588) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 7822230229749414133804) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 8707601870102859120652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3154370575) (lf 1135017065582231619) (lf 3154370575) (lf 3154370575)) (node (lf 1007677) (lf 864786791201767470) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 1153029266679037972) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 7895981169550786134046) (lf 118209782145171) (lf 118209782145171)) (node (lf 680003) (lf 864791189248278582) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130517868833275972) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1098969576328593446) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 7822203205952626606120) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302231115) (lf 123158724870216) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944442740780) (lf 7231763262812585050120) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3187075) (lf 1153055658313941062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 918841538044854318) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 7822284272944942678060) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 936833944040112140) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 8707800028486463782924) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 663567) (lf 123158389325902) (lf 663567) (lf 663567)) (node (lf 2056363) (lf 954858784151945262) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 137999715598372) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 7305793441184017317910) (lf 3260681) (lf 3260681))) (node (node (lf 156136825651220) (lf 9371756724247253647390) (lf 156136825651220) (lf 156136825651220)) (node (lf 112713432342661) (lf 1144014369366589494) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1062958374113345606) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 936856480001851448) (lf 3457357) (lf 3457357))) (node (node (lf 3825541157) (lf 100066832859176) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114897932) (lf 138552156323916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 7674593206973476683784) (lf 139104127393965) (lf 139104127393965)) (node (lf 1335363) (lf 140753863868504) (lf 1335363) (lf 1335363))))) (node (node (node (node (lf 1138821) (lf 783718705078321192) (lf 1138821) (lf 1138821)) (node (lf 3020251149) (lf 1008898681950814248) (lf 3020251149) (lf 3020251149)) (node (lf 44535523106831) (lf 9372081013107238862932) (lf 44535523106831) (lf 44535523106831)) (node (lf 2105583) (lf 936823495189987336) (lf 2105583) (lf 2105583))) (node (node (lf 1138699) (lf 1144013269854748707) (lf 1138699) (lf 1138699)) (node (lf 1098977826827436180) (lf 11543363628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 1130511268139532302) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 8781388847497343172622) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 891803996086911014) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 9002758795676143108132) (lf 3473695) (lf 3473695))) (node (node (lf 1351843) (lf 1134993975838097438) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 954868679756595264) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892551) (lf 138004682096728) (lf 1892551) (lf 1892551)) (node (lf 3408225) (lf 9002902928456405270596) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 1135014319756378152) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 6715398563727063498796) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1130494775062216712) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 639588118806249484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 630797) (lf 12886237248) (lf 630797) (lf 630797)) (node (lf 1107989974220161190) (lf 810743595673223214) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680011) (lf 85222083723284) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 936826793724870670) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10256777044239291965446) (lf 7527028273677414498334) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819226783) (lf 12080234548) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 114359611818040) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 8707800041680603316260) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436549) (lf 7379472340983537303592) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 9372081002112122585152) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 140754334679156) (lf 7315742763) (lf 7315742763)) (node (lf 3244399) (lf 936857580050448454) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 954857684640227372) (lf 13221666949) (lf 13221666949)) (node (lf 4362461229) (lf 9371756731943835041836) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158293) (lf 140747891343368) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 936825693676175372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96217938911371) (lf 954875276826345539) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130494776001740822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260675) (lf 936830092259754004) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145159) (lf 9371720695450234617886) (lf 118209782145159) (lf 118209782145159)) (node (lf 1728707) (lf 9298023804341949300790) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1130533261996294212) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 1153029267886997542) (lf 3162439) (lf 3162439))) (node (node (lf 6715398561535624495238) (lf 9297942731852075089960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 963882476215320652) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 8781289765007005958152) (lf 139104127639757) (lf 139104127639757)) (node (lf 3416479) (lf 1098992666073038928) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 954870335063883822) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 9298023798844391161900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 1062934733606715404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280365750) (lf 1107962482066653196) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 663561) (lf 138551552344142) (lf 663561) (lf 663561)) (node (lf 4362575925) (lf 1135002771931119662) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 936838892849070116) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 1153029266813255702) (lf 3408145) (lf 3408145))) (node (node (lf 52228882882575) (lf 9371765731446508404766) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172896167502018) (lf 8265105215404137693238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 1130538759688732742) (lf 1876133) (lf 1876133)) (node (lf 3457359) (lf 108857557303352) (lf 3457359) (lf 3457359))) (node (node (lf 92919941079177) (lf 7822284270745919422504) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 1144030862041055310) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 891787497708126216) (lf 69826438324271) (lf 69826438324271)) (lf 878296495940796446)))) (node (node (node (node (lf 1138823) (lf 900827139132686376) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 116559507521576) (lf 7315234829) (lf 7315234829)) (node (lf 100948774286038799349235726) (lf 139652339056726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941713) (lf 1153035862943596552) (lf 1941713) (lf 1941713))) (node (node (lf 5033517067) (lf 963877534855512118) (lf 5033517067) (lf 5033517067)) (node (lf 31339772698647) (lf 9371900847131911159852) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 936833944174329870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513899808129212) (lf 747675609374965774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117110136283269) (lf 1144037463741677664) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309023) (lf 8265006135112823734324) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 137999850078246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 1098968476816965668) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1135012667535769664) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 17181925464) (lf 16040911015) (lf 16040911015)) (node (lf 3539297) (lf 8707800059272789360708) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 7895990184446622285868) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 1130511267736879112) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 6051207673089068548108) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112711552835717) (lf 1135014321366990912) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 7084369475098456277038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1130517865612050452) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 1107963581578280974) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671546503) (lf 9297915704756752678942) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 129752774836280) (lf 827427) (lf 827427)) (node (lf 3359035) (lf 1153035864822644772) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 7895981175048344272936) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 9298077857433082495048) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819)) (node (lf 3342703) (lf 9076734941847163109446) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1543577607) (lf 13087637548) (lf 1543577607) (lf 1543577607)) (node (lf 532527) (lf 7896026213243641315372) (lf 532527) (lf 532527)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 7674728317161321299980) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 95667109314694) (lf 13691805772) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 7822320302841473335342) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 7305649325995941199894) (lf 3416479) (lf 3416479))) (node (node (lf 1237129) (lf 783713201815928862) (lf 1237129) (lf 1237129)) (node (lf 55531042086981) (lf 109963377180726) (lf 55531042086981) (lf 55531042086981)) (node (lf 1597603) (lf 1130538759554515012) (lf 1597603) (lf 1597603)) (node (lf 3293511) (lf 936839987864404006) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707295297670) (lf 98967321215016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6125057697579801018376) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 9076861048134287851600) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 7822320301741961707564) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587159) (lf 1107970729880502284) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 666610813934665742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 9371900848231422787630) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 1130533259848810532) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 1153030366324899862) (lf 3162391) (lf 3162391))) (node (node (lf 10671546511) (lf 9298023791147809767454) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 139650191573046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 114359611883600) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 1062963868517138488) (lf 3359063) (lf 3359063))) (node (node (lf 92919873962120) (lf 9371810772940340330536) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323533) (lf 15033172046) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538450182190) (lf 1107960283043135496) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 918841536971112478)))) (node (node (node (node (lf 1204363) (lf 954870334661230632) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 117659019165736) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 139654889193596) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913395) (lf 1107960283043397640) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 123156845821996) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1130534357884059662) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902398014) (lf 78071231610894) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47830836371475) (lf 17046986878) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341855) (lf 109963242962996) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401323098192) (lf 1130534359494672422) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 882795692824231972) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414894044026257412) (lf 9298167906335885885470) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 9371900858127027437632) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 1130537662727225452) (lf 1892553) (lf 1892553)) (node (lf 3309923) (lf 1153035866970128452) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9463472261) (lf 900814488306475052) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 7084360466799689891884) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 8707538819708075819020) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112161729912970) (lf 954873085252239432) (lf 112161729912970) (lf 112161729912970)) (node (lf 35737953542185) (lf 7896026214343152943150) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 17249050817) (lf 7674584206371291693076) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642887) (lf 7084324430306089467934) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 138550545711156) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 17181925432) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 9076861023945032040484) (lf 3408193) (lf 3408193))) (node (node (lf 100617059377319) (lf 7084333443002902364200) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 1144024264971239496) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429645) (lf 1152998479547695112) (lf 68726792429645) (lf 68726792429645)) (node (lf 3277175) (lf 1098987168514900038) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4764852231) (lf 878300895061114926) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 9371765739143089799212) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 85221546852364) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421719) (lf 891789697939456012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1006739465) (lf 116553870327875) (lf 1006739465) (lf 1006739465)) (node (lf 1466539) (lf 7822338317239982850094) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1130538756467507222) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 891795194289520662) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 9297942726354516951070) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 112162400469046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 936857584546742342) (lf 7315693637) (lf 7315693637)) (node (lf 3244363) (lf 1153035864956862502) (lf 3244363) (lf 3244363))) (node (node (lf 22542605918217) (lf 819747496393097256) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 117661435084876) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 738665111585325064) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 1108015258624950360) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4899282953) (lf 819754099167117364) (lf 4899282953) (lf 4899282953)) (node (lf 93091568025196665124454420) (lf 7896125292435443646508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003799) (lf 698140415144149006) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089211) (lf 675618015336906766) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1130538757407031332) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 1098960780235833366) (lf 3391773) (lf 3391773))) (node (node (lf 1843359) (lf 9371846796239801221150) (lf 1843359) (lf 1843359)) (node (lf 56630687948871) (lf 109964048269376) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986864231) (lf 1130534362313244752) (lf 7986864231) (lf 7986864231)) (node (lf 3342681) (lf 17180590136) (lf 3342681) (lf 3342681))) (node (node (lf 11611234443) (lf 918826688195428392) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 17046683726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 882780299661443080) (lf 17114718439) (lf 17114718439)) (lf 10940039198))))) (node (node (node (node (node (lf 286739) (lf 1144021518340046878) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 9298077839840896450600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 9371954912317672259668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 891787498916200456) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13490004101) (lf 12080930868) (lf 13490004101) (lf 13490004101)) (node (lf 846776247694688404) (lf 954857684640317484) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116164807) (lf 85221681070094) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 7305649321597894688782) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182981059645083369476) (lf 14362894422) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 7822239241346715402292) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 137999849816102) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 7231871364596804927524) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 963857187447881758) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 112163071557696) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 140754334384208) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 891820484265033796) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 138549740404776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 7231763265011608305676) (lf 16577880243) (lf 16577880243))) (node (node (lf 106501) (lf 954868679756505152) (lf 106501) (lf 106501)) (node (lf 135802505322663) (lf 7084360467899201519662) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 9445881521099734106302) (lf 7674737325460087685134) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777031044682629126) (lf 6420223629252828135454) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 138001863180344) (lf 17248821469) (lf 17248821469)) (node (lf 3195179) (lf 9076689887159191650340) (lf 3195179) (lf 3195179))) (node (node (lf 125906229469349) (lf 6420241649148895789096) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166948361) (lf 9371954901322555981888) (lf 48933166948361) (lf 48933166948361)) (node (lf 126459139653800) (lf 1130537662861443182) (lf 126459139653800) (lf 126459139653800)) (node (lf 3309933) (lf 140750642413636) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11074117765) (lf 94568939372588) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 8264952087519248678956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1071941932593037320) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1153011673955860492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301854223) (lf 1135017070347386952) (lf 5301854223) (lf 5301854223)) (node (lf 1007679) (lf 7822284274044454305838) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 140754333892628) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488007) (lf 8264916051025648255006) (lf 100615985488007) (lf 100615985488007)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 107762542116932) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 7305793449980110340134) (lf 3178821) (lf 3178821))) (node (node (lf 100617059360903) (lf 7895990182247599030312) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181295691) (lf 138551887888456) (lf 7181295691) (lf 7181295691)) (node (lf 16980484331) (lf 7305550239107557474312) (lf 16980484331) (lf 16980484331)) (node (lf 3219847) (lf 1153056757825585222) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 95668451000366) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 1130517865075179532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 9076734909961325903884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 106505) (lf 639043) (lf 106505) (lf 106505)) (node (lf 2056347) (lf 963865983540903982) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449))) (node (node (lf 156136825651212) (lf 8264961087021922041886) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941733) (lf 1130533262130511942) (lf 1941733) (lf 1941733)) (node (lf 3539277) (lf 107758045659192) (lf 3539277) (lf 3539277))) (node (node (lf 2751766537) (lf 9371765736944066543656) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 139651667968076) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 747672310840082440) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 756694358199435294) (lf 9076870070726705397868) (lf 756694358199435294) (lf 756694358199435294))))) (node (node (node (node (lf 1204357) (lf 878297596123529256) (lf 1204357) (lf 1204357)) (node (lf 7315234859) (lf 11274928168) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806735) (lf 123159664394326) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958097) (lf 8707800026287440527368) (lf 1958097) (lf 1958097))) (node (node (lf 1006739467) (lf 1144013269854871604) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 1135001672419491884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 891797947900542990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131228) (lf 9076536752677232869390) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (node (lf 4362592303) (lf 9371765743541136310324) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130512369261789222) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 882795691481956388) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 1144001175227056158) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 963875879145553984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892519) (lf 138005219033176) (lf 1892519) (lf 1892519)) (node (lf 3473761) (lf 9076689904751377694788) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630585349) (lf 1144006675268616232) (lf 4630585349) (lf 4630585349)) (node (lf 3154436111) (lf 7084333445201925619756) (lf 3154436111) (lf 3154436111)) (node (lf 123709085556937) (lf 85221278416904) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300565) (lf 1152999579327774732) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5167751181) (lf 12885450816) (lf 5167751181) (lf 5167751181)) (node (lf 1107989974220161174) (lf 7822230230848925761582) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696389844770111562) (lf 137998641856532) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17249067261) (lf 8707800029585975410702) (lf 17249067261) (lf 17249067261))) (node (node (lf 10671546515) (lf 756691604051656734) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 1144013269854961716) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 138002668585016) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 8781587017975575740452) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 7527046293573482151976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 918844280381472840) (lf 13490512069) (lf 13490512069)) (node (lf 7449960523) (lf 140754334695542) (lf 7449960523) (lf 7449960523)) (node (lf 3260783) (lf 8707800060372300988486) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13221798021) (lf 1008900885470511148) (lf 13221798021) (lf 13221798021)) (node (lf 385069) (lf 7527091331768779194412) (lf 385069) (lf 385069)) (node (lf 64327403610181) (lf 140754333794312) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041811574325428) (lf 1062926485121597452) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96217938911367) (lf 954875284275494988) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 85222217941014) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 9002947938064399990804) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551422750854) (lf 6715398556030482104350) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1071964473856475204) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 7674737338654227218470) (lf 3211591) (lf 3211591))) (node (node (lf 8486322024707362447522) (lf 7084360464600666636328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 13690847308) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1152999579059339272) (lf 139104127639725) (lf 139104127639725)) (node (lf 3441021) (lf 1107999865461997648) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208351879) (lf 1008901984982138926) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 9371810775139363586092) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 1130533258238197772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050111280234678) (lf 140746884317196) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1225023080049508360) (lf 139646433083459) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 532541) (lf 1144009971320078382) (lf 532541) (lf 532541)) (node (lf 1135030266232471756) (lf 1130517866685792292) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3457297) (lf 7674737329858134196246) (lf 3457297) (lf 3457297))) (node (node (lf 1288081172555022350) (lf 864777995108745246) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 7822338331541218279556) (lf 123157516910646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 140750777180230) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 1107994367903711288) (lf 3539279) (lf 3539279))) (node (node (lf 11342766245) (lf 8265006128515753967656) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871693) (lf 1008923970718318670) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291535) (lf 936823494652919816) (lf 69826438291535) (lf 69826438291535)) (lf 783715955963707422)))) (node (node (node (node (lf 1204359) (lf 918841537642201128) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9298113868637915480104) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 138553498501216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2105553) (lf 1062924286098604040) (lf 2105553) (lf 2105553))) (node (node (lf 9597722763) (lf 1008913531129298998) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 8265105209906579554348) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 85221681332238) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9335178535360133824700) (lf 882783596854050830) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 105565196386356) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 1062940781927301158) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 140748494667812) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 9298122870339612098590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 1144019866924728384) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959)) (node (lf 3162467) (lf 8781587035567761784900) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483200005) (lf 810742495423397932) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 8264925065921484406828) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 891797947497889800) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 7305586270103599759372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 94567463469188) (lf 1144019866924638272) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953558581) (lf 7379517380278345973806) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 85222083985428) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 9076861011850404134926) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282224791) (lf 9371702681051725103134) (lf 12282224791) (lf 12282224791)) (node (lf 17248559295) (lf 117659824472116) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 138004682096696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 1062939679261392932) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 8264916056523206393896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 963880277192065096) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 7305541231908302716936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 1153035867104346182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 1135001675037114412) (lf 2617319431) (lf 2617319431)) (node (lf 368681) (lf 8264961094718503436332) (lf 368681) (lf 368681)) (node (lf 102762974726248130400632900) (lf 738675560435449868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975031351) (lf 882782498684698636) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95668115988618) (lf 1135019264605519939) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564843) (lf 7896107279136445759534) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 137998776336406) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 7674584207470803320854) (lf 3449251) (lf 3449251))) (node (node (lf 1220745) (lf 7895990176750040891422) (lf 1220745) (lf 1220745)) (node (lf 46734412128261) (lf 9371846809433940754486) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 140750642962500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 8707800042780114944038) (lf 3342663) (lf 3342663))) (node (node (lf 1384489) (lf 7084369471799921393704) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 116561923440716) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 738665109437841416) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 1153051260938453072) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 140747891376140) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 6051207674188580175886) (lf 1024123) (lf 1024123))) (node (node (lf 14161191059) (lf 1008922877850550356) (lf 14161191059) (lf 14161191059)) (node (lf 499757) (lf 8265105211006091182126) (lf 499757) (lf 499757)) (node (lf 8523620447) (lf 1071946881670430756) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 936831191771381782) (lf 3277079) (lf 3277079))) (node (node (lf 14966579343) (lf 900806792127774750) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 138002668650576) (lf 16443547813) (lf 16443547813)) (node (lf 3424599) (lf 1107999865461932088) (lf 3424599) (lf 3424599))) (node (node (lf 1400875) (lf 900812289685913640) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1135030259721961550) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 140746615619592) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 89620801503262)))) (node (node (node (node (lf 1335435) (lf 963877533915988008) (lf 1335435) (lf 1335435)) (node (lf 846771849111306380) (lf 9371909852132142661672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465229) (lf 698134917183275016) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 140746615881736) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 1135007169977540662) (lf 13624270987) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 9298167914032467279916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 1130538755930636302) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544365527102) (lf 1098956382189060110) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47830836371463) (lf 17046683715) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953575607) (lf 9298059832039456702516) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 1130537658029604902) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 1153029267752779812) (lf 3211559) (lf 3211559))) (node (node (lf 99517413531813) (lf 9371954882630858309662) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892521) (lf 1108015261108060268) (lf 1892521) (lf 1892521)) (node (lf 3342691) (lf 1062957271447437380) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000343173) (lf 900827139401121836) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 7379508371979579588652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 85221278679048) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 7305649320498383061004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828891447050372) (lf 13423108168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11511056563710617616424) (lf 100067235512366) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 141304224555201) (lf 936830091722686484) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14429905047) (lf 7379472335485979164702) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 139650057355316) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 891820488761327684) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 882796790993584166) (lf 3440961) (lf 3440961))) (node (node (lf 96218610196615) (lf 7379481348182792060968) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399305) (lf 7896161336625625464904) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 5534662808028219293704) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309943) (lf 140750776631366) (lf 3309943) (lf 3309943)))) (node (node (node (lf 2617434119) (lf 878307492130979886) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 7379562415175108132908) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 882790748511567884) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 8707754992490189996044) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122893) (lf 117658683621454) (lf 122893) (lf 122893)) (node (lf 1466523) (lf 7896125293534955274286) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 140754333909014) (lf 761933) (lf 761933)) (node (lf 3383707) (lf 936831191234314262) (lf 3383707) (lf 3383707))) (node (node (lf 1269899) (lf 9371729702649489375262) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 9371864823832450269238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1130517868967493702) (lf 7315693605) (lf 7315693605)) (node (lf 3293515) (lf 140748629147686) (lf 3293515) (lf 3293515))) (node (node (lf 3825541159) (lf 7822239234749645635624) (lf 3825541159) (lf 3825541159)) (node (lf 100344237589254090412032012) (lf 9371909871923351961676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 9002749773083725561864) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506559) (lf 140753326932056) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9740205152082650513412) (lf 900827139937992756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 1130485979371716622) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 9076473702282449567758) (lf 2056435) (lf 2056435))) (node (node (lf 3556941843) (lf 14228676692) (lf 3556941843) (lf 3556941843)) (node (lf 12953559213) (lf 9298167915131978907694) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 140748495478820) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 140747555405846) (lf 3440925) (lf 3440925))) (node (node (lf 1843393) (lf 7896125284738862252062) (lf 1843393) (lf 1843393)) (node (lf 47834057990151) (lf 9371846814931498893376) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927751) (lf 1130537660848177232) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 1108015258624950328) (lf 3359067) (lf 3359067))) (node (node (lf 15772000427) (lf 7822338313941447966760) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 1144052852273938510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 9002893888271801679880) (lf 16040911023) (lf 16040911023)) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p29202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c1c2857f01c63cbc11d8e88800f08ac02c83410b161b8c37486e10f8e1ce43e287990eae1ed437a80e301ce3a24720823b1e5e16a42bf85f5070a1a6423890bd0cd605ac30d8125000e14da897c04501c6430c744512d80b20d046778ced01c6039c7448e41012e3cac2d185a522523c6c017807f0dc61f1c3a4835b06ba0f542288ebd2257011405c5129812e063c1a3804906e20dcc01283f707da1104266912782ee034a892c55d1e6a3cb288ac05922050a9e15182a705d14426798861f0a6614b437486e70e721e243ab8723070a44242388479222a3c22891c7c70f3214da890c18f03a5447e2c683af223b15ac2d3511b83d63c4288cc7550bee1e243d950b9830e015c2c2c5852171445e11885f69e6b184c79a51158ce20aa476b51138dfa1c22888c20305d1443e78d83af071d42ae8558748a21b00bc87a510b830e161c0dd51098682061c2c381bb070a0a4c2388670a20f08ac06d51058eaa43fc0dc51038682160c23b8384a20301340ac50ff8f121c8a87ec4bd07f943ee2a58606a1f300ac0a88ebca1ef08c40dc50f5867e1584227835c8dcb038c7448175092f038c24b4029868205ac3a986e5070201fc0638029092f42f47444495892a12ec24b505780ee415a879c43d092543c630f85750aad43be0ab8ebc8e870d1c3a150ed808a430a014c02d00523902093c341070a049c875d0dd0ea543a62c1847f0709439e03f90e58f121b9a159c59700d60e42158c2b105aa0aca866c03d2199438e32282650c9142b60c381e3037242b403f438b86920e2a870c18701e60a540dd90df82561c8486ec7b10ded436e038838e8523069408a828d85220b34146503980ee40e286cc1390a1e124a327c4b709620cac35446498c9e14f432450d7885e139420341b38af206ca22ec45d0999435604b80b6a1a7187c32350d18c3e15d432340af815e3992867c327055506660c28033042e0662866c097017519ce33e867b0d8519be33785450ce507560c7859903a9432e1909052844f03540fe8097044d1cbe3e1872ea1931644351866ca18f088411481fd01714316336866b05521242861c097017143060af80b8a17f10fc31450bd812e034a85dc19103fa009285cc297037542de00c8556a16b161c1c1c341070542ce1a0806307091ee638c87b10f7142c613082e8a15f063c2ca8556a15b036437047158e2a42ae3e386e2a1531d343e286e0a0f3005c83c4cc383f608fa3e5cd3904e2330a36ac7cb0daa1e3428b50a7867e0d6a852c7c50e99276614b89d8a14706140cc46858cee1a12850c67f0c42133238ec2c10e3a1f14398509f8c821a4a84ec3c509a60f7a84dc1390a1e05e2060c51106621aaa05ec0bd001a030284cc4e906c20ffa84bc67d0a1a199c35450958632032c0b950938c7a18dc2ab474185f216fc34446b98f221e4c3a046958cfa0c9428486b90d52164418084e70d2a16c484543e58a12424a1f0c3e109520f92849c67d0d72424619286aaa11f145c2298164a11b13b434a508b8cf61a4c34a861f0ade155a844c04d06dd1b2e2228023002e124c2488597071d1b2600486cb0d91421e04d83eb01750e4e03a8392a10b146434f90838fae1e2a1c9c349091a165c1c95081865e1ab283fc56b06d9117e19586a688b7116c22f84cca0fb144c0c0507b8b1e074a83cc01d01a541de13482e88ef713a42014733a0da1cca367c6cf0ef61292356c67d0d5941d61a3818d009e00923bcc43d0999000600280010ef141ce17e8180a0e3327464d84cca0df15e402783708e971e243a54779820e1de4252506d8f8e1c52835c3b320d3163483140f581ea0ba2050c15f0141419e3d8877aa0cb027c069438d86920e32831c349071d41762c9859b0481415e1a4905c8e0f415c38350618bd2091282fc4150fbb1b6438646df8dbe1c1a3b6c7dd0ed941762cd838ea0b716640e95059831e075282bc7d90f15415608581110049414e0fd8244a0a313a4233476989ea135c20a86df0ed1413e1a48392a09b1ddc28c504b8692166c1c95049831e166c0ea5047887a11b2822c7d90ed11bce3d886f28f4b1eec3d250438c3e1912820c4e507fd1de63bc86f0a07f139c182903d8cf61a5281dc7c70e9140e62cd81d28eeb1f643ba50378dfa1e3236cc6d90ed91b7e36f878b0a311dde800878c8daf1b5c3bb50358e961e2438d503385fe408a3bcc7c70ef11a9e33e86a6a063056c0af80d28f9f1cb43e187cea05f07ec120502d8a7219b2815c6db0fa540a605185b92045409e2c8866ca04b06440c982e8a04707ec1125021879e133280fc67b060e179434b47978cee1e5a80ec06501160034069501b80da034a80cd0070669405e39e86fd8f9a1bf280ac19f0606087a395c7cd0e55404e1a5834d0999404605a81a9044d403e07e862b08d14036130900b83f60c0c174500989c20592803d0010e794016187830d156d1e5e27086868e8715d41b940d98f8a1c7206bc0d7002a036236ec6dd0e851b1e36387970a6d1f763db87dca00710f423450018f9a1f2a7ffc06501a53ff639d8ffb8fb21c1a7fcc7df0e1f1e4c38747d78fb21f5a7fbc0a304493fd618182209fe71f5c3ec873a8e0713d427c898a8db71b6c3814ff1815602b45404fef89ea146228ec4d705de059228dc3cd07f9129e28e84a70a353fb62db82e30999) (ReplayFast.packedGroup 6 0x12ba1e5c75d07951ca63ad83ca8e4f1d7c1e542c98e6e0b220fcc72703f11b3639481f880131b3400446c58d8a0022368c6d100111b4e36980088a670174299508580c6442a159c349056541fe1d09114a0f70d2486d41b3831a06ca837c67f217d06662af8198a0b7018c85a504982b6426a81cc67b2119407e2819094a01b0d1c8444f358cfa4242799c34720fd03ee0ae80fa8c5319fc31442078322081a352c67d0d491aa633e86a88d5719f435541d1831e07420e7c18f039d0f4e1a583d2836306340d841af831a06ba0e6c18f03990dbe1a3836e86eb0d1c1ba45b78d0216da349c67b0d251a4633d86908d1f19ec347439186920e42136c19304d905e60ad81788d2f19ec34b479785f61e5a1b8c34706e10db61a3836c99df01cc677448d8b2e1232798c32b212d030633e80c09e5f01dc8244f2d868e41ba795c4ed203d3c8602e80631d013c6e1f983709e230b7416b82ac9e1310f42474229825e0092111c223059e08a276bc3b120c53af603590629d13164c83141278ae2049a720c32720191c9639c87249bb70f3c20147a38b221e8a677c18f0552416a676c6c90e9d1f0622b878d0ee31f343b84535868214d2230c01d022d03de07b84cc88bb118422e435d867e0d720ddc18703751efe0c38533046a44123d1c6a30cd500ae015807e8a6b11e41c243f7830e43da1c7c0772095000e29a858d0692000c1ca83f7071e376a3ccc48b0f3112361a48075091a0e421fbc5350f4601c41fb47b580be43823d6c4e908d10e3e035838e8f4714d4001839520d11df627b90848e9b16a42fb47498f8e1e8a3a3c04303e2022a38ec1e30b0b0a5c38e85848e6b1eec3d6435b842a15741ee835a8dcf0a7423f90df221514d679080031e563c443738f090742376c29a81df0b0e018c23c90e121dd1bd62fb87250e721ed2373cf2b00060e841cc8ddb092e3c6a0e9c7d90e6a0b22001c00303a601c4744806b0dcd074e0e980028de3187c33546e781c6376a0e9cf2103a601a403380511e12161c7888ed706821b9a252c479094914ce2bf84130705074e790805103a601cc0368135027a04ec7848f111bb6078c7448f2b01e23ccc2c586710c3e054479885871e223af4146802b04ea258406290ac83a7376c7888f2100a23b5c7958479094a074c78444a5868212920e9c1d31bb512960f185870de204aa0e9c06f07ed04ae14a910a8007000c6ed86f90006376c0aa8f111e4204ac0448ed7094a3cac23c8061077a3c6c1a081d321dd129614982950949074e8928124825714d478880610a66022c0088043007e3c6c75e86f51e563c2423c858f03a60a4c095453380c214ca37cc3490b1a0edc1c746f7831e40e2252cf0908df063c83d446b88d612cc23740f180c603c2095c0f308a204ac25286f90e721df237acf11052a161c03083411e5611e41c287530f621bdc09580f321dd0dce1a383728de343fc1c246e9898612f424746e7852a3cac23c83850eaa1e2439181df22151b9616e823e8a670d040eb81f11e12061c2c382950a6606ea29ac1551dad14ce39287390eae0e1423c8f2a8a6314f433544978b1e07c41acc3bd2239049601c845101e60d740958747000f1f1437a40039e2207ac87480030dca3b5a001c00700063cac79785310a5a015403f86e30dd21b9c3e387390f121d2437887c10e460d6478481251e6611ec14c865a86b314d42968295037504960718e8900063cbc2c68349000e15642998cef19da063c0928f1b0aba15847968f310c3e155c24b8ebd08a203cc1ac810707aa09bc05e85cf0c8d125e0718e89008a44bc2e890d4824f0d1c0248f348007446c00140f1a20643fc2c240039e22001c79080e31d12039c7208f2b012e01642ac85310a5a01ec3a68f330b16000c784818f21f2074c2d382a907823b5c1a3804908f2125c012816b01e2049a3a6c059220611dc3aa874d0f121f143df86e10cb601fc14c912ca1f3163c79580590ab233bc67685a522523c6c0178561221201fa2c2c1870b0943a60738e4086b716a42e0405381e604aa003d11b000e015402980e71dae3a248998e40800f001c790835b1e5f16341a48f2e87ef038c744435b80fe001c79086e30f8e1d242c683491e560d6c887400780b2001c79983f71e1243a476b90f9000e016489a807ea1d30d0414e90e9221643fe87f8754a26b3ccc37487390eae445479543f7800e3ccc0c7805919de33b407180e71d12390404b91350e9a1f143709137004e00bc0158f1b1d7a0d1c897802507ee0fb407b84cd02ee125a89bc05900fd44d61a090e91dae44ce0ba90bca2631d243e386e300fd3cd61fc8370800f3cd4003402987ee0fb4266400780523c841a4858b000e3cbe017910e8f33121c266400780523c8479580071e12015c03d81f5223e01fc3cc8f1a8053001c7848f2b1e22000e0738e4101c63a24001858700ae3cbc11590ac8007000c014912da1f23b5a014c58700ae0a5423c812b024e1bdc3d880289e5f025c06a45f584560352003c0070bea3c823ccc6e30f8e1d241ad45f59e5633bc67680e301ce3a2472081251e3600bc1ad87490f8e1b8c03f805507263b5a1adc02f067e039c720835b06ba0f54228912f1d7904962b583af2251001e0c78f2d0b160d0402c912d03a2074c14982a91dae001c03f80031e5611e409586f70f62)) (q (ReplayFast.packedGroup 6 0xe842c3807f21520e1281ac1e52069429e2b6904b808206ba019c1e500653c661db8f18a06b00ec76c903521e93fb60388e889fd700bc89890f49fd311c41498fec8f6f01bc3db4fe7808e06ba0cbc271032d3cf62bc8f3c9fbb188c1364fd5809615dc14281b09f8301241b74fa98af2013c1ba4f7f8a9614ec3254f6180ae0fda79ec04f06e53c762b583b90f113c060268f1c8f1301243c44e8d83de3a32739c56b1ce50fde2c083f69db309cc76c4edb80ea41a273bc58d1ced3b662b1819a9da7044c1454eb7879a16da160c73305813a3e03890689cef0ecc83d4e73875e0dc2710c59b03a1014e0298e731fa9014e02980ed1c4139ce30b8fea806700cc10890a2807300e4138819a8377017c14a81ba9ce315dc0d84bb184c20c9c15747578962124a398c30320451c8608990028de704cc07d45f58ada06ba0dbc45106b9014e0aa8f010de639c401e85f51d6e016c3988fc100d60edc3e2838d01163d8423881d7045e3dfc14a81b70e4243740298e768e633c042fa8eb70de639c401e8fdd17623b4c02d803d0b0e1d5c23c83850e620e647ea8fa90ad61e225d8ceb7077e03947ea45f58de639c401e8f011fba01942fa808b072a2ec47b0805f076e3f0423c8587070a1d5e3ab8725212e3dfa5d8c0650de639c401e85f5012e063c5d88fc10692166c37b802503a20c9c6d0c267055d2ec603285f50f6e3f9c3798e71007a022c1ca8f011fba36846cf806108f215fc1c2874f20760ef47468fa91e7a159401d90a707aa430a2fac6f31ce23c047ee85f51d1e0e545d883b71f812ec602f81d7012e019423c8587070a1d5c3928bb08beb1bcc73885f51efd1cc623c839d070917d6032803d1e0207cc0eb80971ce61cc406c8ed903e23d8402f85f5036d3b6614a8ed38f8a3d82739cf3d03ae39cc14a8e8f83e23d82739c2c104e239da379cf011fba037c75b8e8f1db2075c7398fa90086055c7bf8ed301e600c482581f31e7a09c40cb87190de6041c224845306e615d47f44e739db2019401a8e731db6412e108904a9db7075c0ab8ed308a23b6c825c1f31e793b6e2b290a3206a0d7276cc0650146022c02180411f523cf411182111ce626b40f28f7e9ce70e8c1cc8e731fa93a3e07583bf1fa93a362c7856d1d1744840e881b11c8206ba743c57903613a1616b82248ea715e40d746f980d61be2367c6cf0ea533b6079808f00620d0467685349d0701ac8344e8180d60edc0454e7782ae3b4a739d06b1f81278602183bd0115101e158829513c1100620084b5080d1eee2c380630462102c3dd4bb18bea06e23dbc23b0f6d14b676c84791db50ace223862701f504967408069176204948258e86824b2ec474082b3072a022474581251d1a15fc0aa8e7700c211e429a875321ba01a40ab8e731d06014c14982992242166474741259d1602241a08069072a1654890829302ae05547398e7700c211e402990dd0ea614d42968125077a3a1229ac0610a6942b63c58516a13f0c7c19d509d8a2e1cdc3c6509b84c20a1a790c59903a13b56101855696a72d4c76a4e8197623a2c5d881551cee3a0415983b71d0e161c790839508f20e143ab87251d06425e0ef812aa12b077c078509189ce1a3a847c593209d42363ae86faa113138c23347a38c3e1e8a086c10d01f53fb60dd90ff07093ce611781b89e4f010c712c56b06e10ace78c8e25056600f40aa8bb11cee3a2c743847900c2055c73987c51d063a0414a858700a643ac1c24edb88fe3ce276cced908ee3b6a78dc4790f6938960018f1b1763039400147c795ce048455d47c583e201a404547478b161bc2159c74702aa000c3e387c51c4a3a1473b8e8b07b20acc74384791762055c7398451177e13a471ac46709860ffa5a9c47908f63c9a3e3cf190f611d1e0aa87c51cee3a2c78c8e8708f2055c7398e830e8e3a041c8c58703be1ed2159ce7700d60acc1c88e8f1d020a7423d82b116a51d1e03487468f8b3c643e38155000638d420687c49c6b2edc3e280e11c6a11e47214f1d88c61d0a3e3c0030f8e3c6e78c8e87073a3a2a78cc06b07191f1e78c806b0f8d3c661c687c68fb319c433583290f9b14440bc46e781e61b9a3e3c0030f8a0e740708e428f8b038471f47c3879e02823dfd05b0f7b43fc84247bba0b61d5c39281b88f6f16540e847b18f623c8c1cb8f1c8f630e8c1ce8f1880131bcc004479f8b521bd21c8c59b07211e7626b908e8f37166486247938afe1efa38ec0570e391b9e03186e6894b018c25247918d023fb23c4c3471e351e1e1a390f08257018c09547418cee1d023c2c67b213d1a5634a83e48e8b107484e468b8cee1a2a0cec1850339065e0c28196833706140cd435f867e0d7a0dbc187036d0e161a083848373061c0dc46a18cf21a8234ec6790d391a6e33c869a8d0f19dc343438186820e02344c6770d111a7e33c869e8e231d1438847058e8a1c123adc7930eb51ce63c987908d9b1ce436646d38e721b4a393c7890e4d1b463c486d08eab1e243aa47658f6e1d923acc7b70eb11bbe3db86ee8e5b1f0c39647378f9a1cda164c7cd05911d8e3e687628ebb1f643ae47838f621ef21e5c7bb07951ca63e3872883f31f1c0fc46c58f8a1b1229bc79f0a6d1e063ce85368eff1e6c29b44af8f0e12ba3afc783095d1d763bf84ae8eb71e1425747378f02) (ReplayFast.packedGroup 6 0x46dc26584b918e233dc4328cbf188e010c2028d4f07ba26bc0ec8846997f039c638486598e2039c0428c4686bf00d416882e3044a132c0ae84b9098e057c83a8041009610141af8d4f18e2311c65f83dd042a21940d28a41020a119c53d4865935e0784423cd1b0abb163c0e8435f8972132c0af815d20ea101401a804105a20b8c112835f236a057c0ad82150aba0f7451887a701b641c23d3ca3109820b640e885990d5a2a142f98a7886bf012c020815f02ba41d401381a5236a0d7c2aec0e718650d7e10a83dd0aba0d6c5188a410f4e08c43a5835f020a07bc654484181c6314201ac2d105c60894265815d05b212e40af8035220606340ca9075108e009420283491082219410a91bb18e2317c6318c5b048208c40f985a5183e0e6c43048658972132c20282e305b231b46cb91c30482345c11880b110c9210616882e3044a440c0af815d0972132c83a84051082471416882e3044a12e4265815f02ba440c83a8405031a00940ca803505b246ec1209106a20700d416882e3044a057416c815f220646dc42091b90482063c0128347238a3ce4056861718ed47160568c6ca37346dc0af815b2372441c6cb823301a23262883d1b902be056c06d815d02be41c40c78025068e441a8e0c23301b631428dbd1c1236e31b2881c03505a20b8c11284cb02ba0b6425c815f080a0d1c012818f048246fc83891b92382440c63651c1842208546795071a0e208cc1178d1aa0e3132c26084b9098e320c1189070a37f057c0ad80daa207316c6288c57045e084c8dc484782ba057c42341b983b2000a01ac03505a20b8c11291bf0996057425c815f0372084c10a8c57031a41d401284050692318c8e08f3918ca232c2069102a38308540af815d0426315c83a84b90996101462d82e305b240c411f8c51238208bc2df8864a383316c17182d105b212e411f8c51045e184481e887a908f06bc0c6853f004906e616882e3044a46fc01a81b90972132c2029031108d21161888334908305740af8841108a009279ccf3907b60f5c62f4f3998ca0f746a1484785c6057416c815f02b608fc8dc9107004a211c3f58f391081441e0ad884b108a1fb479cc0cb19160f7462841b985a20b8c11284cb02ba12e40af8347004a211c0dc83b90806210420f80ad18c906e616882e3044a057c0ae8347004a150426584b906e2100c0af815d068e00940ad87eb108e0b648188149237218440658ca0806b132c0ae84b902be31b401a8025031a150467982110372352c79c83710c1e100a79ccc6d05a20b8c11284cb097202b442083b9080506e616882e3044a06346798c6d0422132c25c834f080a02b4420403585a20b8c11291bf1a2e31b40af815b068e0d246a58d65006a161c0318f3919e608442b281d9214606e43894f398a7e06bc0f991c08373036479c81b9220e32628dfc4cb02ba12e40af818f004a0d1c29f8405237e31b48de8cf3035e470e0f691c181ce310a8dec211237946fe25c84cb068e10148dd84b909960d1c2028213108a46fc62f83d70c1e31928dfc34707ba0f6c6a183470c22355a8ddc53f237608548dec0ad108946ee62b81ef035d46e60ae815f106620c401251b78426315a8dac041183e46ce0af815b01c6034c6285103a06231423c2c4eb060a1e12367c4770d9e440a8d8c0b102cd46be0898158a35b17242ea8556a3570d341a484908e7f15c42b78464853f0c3414f83350e5f1cbc39f51a98d0216d62da84cc829306440c7823e8287050c0a48024a34f10c42ec84ed087a0d842ce84650a36424a8d2c4f70cf2135c39b51a3887a119a8d0c2010489467e1a3834b07f9467626983e2a337174c2e38556a33318e431f8556a32f151429c864aa32b0f042c6904ea32717642025191837a433c16e918f8c1a09028c6c4d722ed462e26b9177231340dc28b5187884a13d48c2c4d7230745dc8c0d0370a3145fe063842502e61c1c253517d898612f4249517b82e645e63838516a2ef0bdc05581669bdb0e5c1d28deca2eb06f4121517380e21262123c1c303e9090e12382d7048545c62ec83fca2df10ec3ae516d837a0ac28b5c6b522cb18048b25169963a0adc5aa5167837a3c467888240a2cb0cbc35551638b32073a8b0c44501f5457e180903ca2bb12cc249515b80de07328acc31d0a0a1a7a8abc50d1e6944a607e9128a0c3030c8305155837a09023a0c4dd0e8109ee319827a87c70f141f15153838e433a8a8c5d70b96155a8a7c62b0f2d4536189869ca2970bd43198686a26b0c1c89a514983f60cbc122514784c20a2a8a2c4bd0805450e0e182aaa28311a489fc4c3080509ee17a827b0d0d44d62739134a27b15d41b8513b8c020cbc120806f048944e63eb869ea26f110407d47738e0a1dca89ac6bb222944ce2b981b0a263067c897868d044144be0cf8288a25b10f424851298c560a2a892c3c5082d446e0378024a22b176c81e47dd8fba105a887c31d0d3a442e7fc8172a213165c1c551058a020f143b650f9814616e411247cf8be61a7a13dc7cf04f51db634f876d082d43de16e8220a1eb0b5c11050f186420912877c6570d3943a687483de82d304140b450eb8b1e073a874c7650e0143862cb8ebca1bf194434e50dd87a613323e8c7d10eca0f8a86dc1190ca20aba862c1bd047d42fe36c8414a16b1bbc38650a980ae))) (q (q (ReplayFast.packedGroup 6 0x1b846a3839d1a851b861cc83971ae906de1c281b70dc11f1e0aa84928dc31b84015479380c61e4a371c03b0aca428a370c15f016e14ce2ee80b8804f009c015838501d223d2265c06f217912e607686e280ff006c85b40278016311c0238049004e00d4015895518862efc2658c4d00b2316c29987c700fe314437090a5097114ce0058c47008a14ca62dc0e3190d314601c90e70e3531360718c8e988718240154bbf8016311c0248615177e0e6c1d28d5c977f34fc1cf8d4292ab002c83588f5805603b463840398aca00e2479c18d008e00923e3c0e319151b8e0718c948a67038c63d44cb801640c225ccc810a6633da1d9d04d0d1100d6015803503ae0e141aec04706b900d601a8c4d03ce184c67f435d8ae608740d7403582aa055c01a41878b160d6201ac1b703ae061c26583bd076e0d74034815f188e00d4860435d8982131c24883b303be131c25c846702ba057c6548d131a1a0d7468444cb83ae06dc0c387c503be159c0eb81e519c206bc10e83848767077c665418787661f140c38d04876734c46568ccf02ba130425c84c702be0ef41db84671a4a1244694835d88a211e447a88f3010600920c3cccf00be061c6988cad0982131c045806500d6321c2488d2908f2161c1ae83bb024e34b462e839d19d90d766988cad0972131c2338d2508a20e645df41b7801600f462340e987ea430201fc23508261f1c4aa40358bba02da015c0e91af200fc01583bf188500ae6c483b31aca01642658d4b006a33cc01d803f072a1304263802b19b212440db81e700fd06de01f83b3099635946a5803519e6159401d839505a212e437186e120764294886835d20fe14d46cd84491b3e15fc2b4861f0e8e365c32286a3207900ae015803519e607a469a402b8766359402c84cb1a9600d46798565007600fc1ca8151197606dc855802a876700fc07483b31af100d6628800b008e00d2628c0e91af200fc0af843101720e1201fc03f1a96132e0748d7918b60e1201fc4cb007e01bc0348c9901c6310a01fc4cb007e310c0178c511a2e310c6b28c631b11314601f8c43099601c46284c6383c220dc66c806d18a100fe68b803f09960b8c26082d9098e01940358067193208fc6b28cd91b121244117847915ad00fe01f8c43074e362201fc4cb00d600fc6b24c5b80920fcc8604c5585c60b440af80b9017a314e02382208997132c621903118a3038c64c44cb899600d4619c03d0115132e17182d102be07cc6238221007a02da074cc3301d231b420d82e305a2088426584b902be02f405b804907f930ce0748c6d0836132c0ae84b902be011c6198c5101ca3262628c06501da310a619d07507fa4302074cc3301d2310a619c0e11932028c0328034985f14140b94c2780ca40c260fc4e105f61a2252acffd066901de03b8e209457138434444a582b606021c8c7050faa1a22083c333030100260048106870b0e441c280df01c6307a1c2c391188e0e1460f8c5100e201bc0368c6318b6315462e8c690742129241bc47921510e161c880e718460e440738c3f01ce0e446238071186e01bc03684c1098e12440738391184e11e4615858701d630ec623805105c60b4416c82df185e0aac14a90970e4602ac056875514aa2d641c2822507320fc46194391988e019c034806b00ca31f4515883708f2055c62980df190e320c1c88c7a98a7317462d839118a5325e2c387b4906f20dc6314c7d98aa037c63e4a2b945631a263ac41310d120de06f8c8e877715c402183bb106d311e6238c752062325c0728c50992f03ac63acc6501be40c464a4c718c26360a62bc13f02b131363098c4c988f185401a4a71822e0562515c0df192d2196623860b1899211e02c8384908316c4857483787e20dc23d3c0590f2307a403f461b83c601fa1afc477215100fe1cc8d88806b00d463680df2062326201ac03505a20b8c11284cb0972131c1af861b0f221e9c0218041007e10142338837108e0efc4204847842a0f7453d886501be40c463d4837898e12e4021803f08ce132c20280410f22085442383dd14f6219465b88371d1232ca432c2d105be04141438a40908f010c307884181d6350a41bc4cb09720d3c1cc840514e11e9e01a835f0c360b4417182250f2240c406f8c228f23132c25c8c1f0086010401f8405236e183c79c8c5318be12e42638c6908ce114453d461b81ce46ca1afc2e305b20d7c81882448be313e48bd435f86be1e9c0af815b01be17c40688c228be3039c1afc7a705a20b8c112803506be211c8db84b90982132c2638791004e315c60f855f03ce428c38980d910ca17c47b08c5a8be316a462b855f004e079c85187170f4a170438981850022004c2c790590be2317c79c833f106e1b1c30d85a30aad20de2bf8c631cee21022f8cc5d18ae0614008801305a20b7c026856b18a60a1c2ab82710c3620dc51586c70afa17c463a865f1499219616882e3044a057c0ad91c1134d1e9e16882e3044a00d41af8847236e1e9c62b886503ae07642ae8c5a90cb46fc6288233010a269a3d3c4b9099600d4021840505a20b8c112835f108e46dc0af815b0f4e21940cc87170f4a0d6c06f80d119152196021815f02b6339c1ee8a310466034464047a78086075c4328ce707ba28c411887a719c121960eb804303b221941ee855d1a1121961298a30908f) (ReplayFast.packedGroup 6 0x954580886f10e22bfc06085db0d2217e42fe9198a413024412a8b010d5e2bfa903c25b14411f3e28087cea40b0cb40c0520386223882900c13d071212528ffcccf23fb3fe40b851fb999e436c0b840918122475a8fccf3d23ef12cc2618404a3eb05d40ac51eb865a41228e7c259154146de0898263025d453e0aa87cca1db05543e68180a1bf064c8db50a583f60cbc30088f52236166481746858c020302048c6852106096c0484c998626453a048c31306060bc404882611932067c0de8cbb050e054c0fa4c99864e09840fd89670fb61c2464c893120c345648308c2e99330c9c09b90a5141902460fd830305e202440cf90150442028c2dc8b5b89c22d6a5b0c6db18850246189822b05e2278c0488967066a1f6c3848cb714362d84498850519312d86189832d02722d84280869d0d3e19442f484950dee40ba852c2af0a02437a5f1c0a316b71a248158c4292cf400437e84e118861a2405185b90e61225e25891448d0b0bc434284e11a4a16e42ee868917c61f4c36d89548d0b420c0fd82f10cfa0cbc300914923ce40bc0c7825b239e1a1485287d3061a259c36d889713c62d6c8e180b5202942960fd82f10d0a1f4c3ea86db0dba0cd48ee91c920291a168528601065e40bc8a4867d03f6056c6cf900b0b32446c342901518ba177487650f9a0021bf418184e11996310c34482dd21f126264c48c2ea1571414855514f8f921f546548d82845304d411445ad8e0a1f548a7409189c20c0c104873d23d61bf48008c4312aa1e5c34480910ab616b28f9c06501151a16181819f0d0947c61328286a3df34b451b412f825e44da8f6c42306f21052366c4370c311a16143828d18ba18ac34245ad8b5a1b343d485c0a3d71cf439d8677199609740e951e9863205ca8f3c15d04c6402a8f2c4e105f6477c0b251c3819e470a8f1c1a9021e0a328c9cf5d1df60a547bc4a69a32629a28f0c0c5063235928efd02b0f2d477651082bb16dd2d6e4aa8b5aa3b706a486141d180e607428bfd17f0e114766322828aa3af096454e50a58c0207ec8a4913b217a1cc480a85b90bba280c8528a0d09c21c04056876507c547562748f38a3a70d8420051d1851a1d4c23551cf84c21804197867d03f6402c8a4913b20611a162dc8684a39b42f480a51cb86060b7413f821ea393028c6214b6196c20aec50651c785ba0b3c1718ed4a38b0b741678288a387033401251c1821200928dfc2650c5146ee13291b985120a2c02581ae9d1707ec181902f048a1cc4110818f012e01bc62a819f03523a2c8058547236f098c01251b58606402c81282650aad46ce27483611a6211928d8ca69049e2b2a8ced19d0df50e4617c84e1072234b28cecffb02e5464e12b89eea2ff1bf4696514b813e025c1ff4d978cca365a897c201004944a60df80cf0485446e12090ef0489081e1e683cf040d443e1008248a21b00842ab4ed5a04a3b54174496786220c344b3510784aa096451b5103808e17d2877c06f2241439e12d8259136d4316565825313dd42de03f855700420352857c26505d142ae062817297ab25545ea50a98a7a14e433847178f4a1c5a853c2e9204a07fc2ab498993122ba40638958a14b25545014989818a03244c4508384aa2bf2838c25b04aa2722826c6250aad3ff603287cc9ec301a40e64f3986c20ff2793c09d040d3886063850302e5367e28883310d59366e30285569b2f197c2ab43e3883e0f8a6c4c1ff1d6d360e36e83349af31e5c07e862b08d5359627f81729ac31bf44aa4d5d8c063ada6a7c32905d1352e0cf8c5d050d351e0ff85b69a7f048427f81709a6b0c0c0cf8c5d051d34c626183fc9a5b13848bb4d2984c204dc1574d2584b6095412c8a2516022a840cf81fb1fe9346e1b0846a9a2f0c0c0d58d1383f60882686c5fb0bfe155a3bec6790ef914d62c385348c3713d48bf405780ae186a3d3c3a10f4d091e04082469a1310748ce4d0589da464a67fc505221d33de181912e832f00dc0cb46cd83121b320fcc18903f10f2e1a183ca8e530d0c394472786861c9a66cc2f719b1333e2828cce996f0c5c65b4c4385f6310a1dac06b076933ce26c914a99db0e9c886474d882615fc119874c8ea7013c3a94ce783e6429a670c3bd1e4d06ce02781b299b3137c8d84ccf863a1a72665c2fb09c21bf4800816522521e5a65fc305022619041454cbb837a433a65bc4fd21dd32ce27284330a5532b626d9176995314147fd87d7193305c414c869c92ab137c4aa4c8f89ee145a645cc870aae19fc132900a990f07042ff902e98d713cc26b851698d331ac63484cc99070b5c640c2cb044100260478031001131f628b8c7ba1061a72638c327218931b628883310d51318e09b83290555317616e82cd033e088262dc241048a025c88d4c51860643dc1444c4d8606067c87b912e988713840b34c3f85ae0b2c61bc5dd044930ae23b8e7c977f179481c4955815a059a47ac32f0c021a9a479c5030d521a9418585e90fba05ca3e6c3310f992196281905f02dd0ed61da8c328a6b14d487f81ba836f272c12a89f081d305740af88f2806b002c831402b8fe6031c45d4027804e06dc0158c3b006a0394611402b8c2a00aa01ac385005640c400580e9004e06dc8188071186e30fc0378c2b006a00ac61d839d0f762192370c6e11ac235741d18d3e8dc3)) (q (ReplayFast.packedGroup 6 0x244190910d06751e8e3159107037a32ec54f82ad02961e8a886c26101220c8417e91df0c560a2c0a8919114412a7e65d817522e91db618a8e2085370c5c2828ccf053605c20dfc2fd01220c8419d86b7243e06fc60b817b0bd230644cd91ef1a5906fe90f8257153e0bf4048832106761adc3b683851442305c17c83911a5a16e410785bf0df6468433b82fd064209040df825d228506fe0e0818f215e0a2c14482e9021e04240d38681221a06fa8d0c2dd238a0a2c0d281a70226169430b837308022f828a1c1d318320c5c5b741bf944206fc90b4a9fa43e18ac8a1476d8eda0bf4048832106762a7c8d890d5016e18348d051efa41e4562857c67f215d46c6022804705192a7e051876d0c562a7c8a1d1df182d2a7e9228a9ea20f477c5114fe7848a08fc2cac59522411de627487789a9f1bf48bb4ae98c3e40b43224ae1946e3f9c1434aa18a0a0c747fd87d723f528de143857705152626194914292b309846a74915a20e46c2103c20705d1170e2768914812347bc2e18090922b176434b45c3922a0c144c4824f240a26244ac8915060a1af434984cf0d2216e481c876d15420c6c51b870902f6170a51bc76d14fe02b43b183e3151526264ac8915060a1af434984cf0d2216e481c87850eda28dc57080ab13121c043b283e315d1473608791cc922b488448a52278092435248ac76d23620bf490291ef0eda05ec48a409181222b2a4acc959244d401e8038796a44f1db404891b0a28309848a0522589d20ff25eac62b23bd2bfe287814b02f12bc62cb866c92b305ec57f921f049e25624c4c2f7195a2f524acd21f0c820bf45789241195a1bec7fd895916020c744c4521f8eda2a72908c5990cd9483e36d87dea3bf477c6965205864a489a57fcaff23df1db41278a9c95ff18ac3b68afe8d171c143454aff95fe477c8f74f279e4e0ba22e4c5f90b91478e2588466a18b131425b8466922b2c044ac831d1229317637d831b1ff642aa48acaff1602256448a91ee9157176c68948a98b1248f23fdd01706691db6454819f0ff60c0c3b685e51a261fec3b6924d0302024445588a90bca067c181921f24360a1c1108c5d016a042416b92108edb1fec90788a88e2f14043b6419d8e2e0672805c06500d208fa09dc13b22a522a69268091115222ac91d87fb0cf643148f381fb2016478c0c084a523864894122500ba476431492681fb0ff619ec18184a520160a042ed8220a18b48ec9269204a0e341c4862524d86061fec926819f24a131760cf830318ba0884628828703fe18e431f815703ea163c03f9058a4a31af42ed924fa1ea0cea926c7fb060648ec925c32124931af419d5235860606a491a5241864a48ce359833aa3ff141418e8261055a491c328811923fd2fe605681628ff71fec920832124092f8e17d8954933f17a48ac45ad8b5a03f44b3c2fb2011245637d8ffb13111fee3fd88e5a4422e923fdcc1717c605ec18192410676492c0c78c1712ce071c0e48d170d6e267c3fd891511ca0c742829248933f48cc33f86810aad259e920817b06060cec60b924d0d6e267c5b8896717f1492606392490e1205ca926cc17248205ec181833b249607ec926806f0c1a0912926d1210bfe432c061899b063a30bc9248708a4970c0c920924b0675259e18a82fb1c42259c384524b8c1a40ba90cc31d2431492617d8966a48f09841554ffd80ce3ff25b0c0a316c12d6e17d8b5aa48b477c621468b8faa1a2a299c533043d490e0aa81f4a483305c5f1923aa47f19141444be3833e0c0c17d8be319ee0a1c31580fd0f2e40ac8044be389c20bec16e8c5d202a16e45f1523d8b161ab291dcafd04a6288291cc17b01ad48de2c5866ca3fb13fc18e8cb7024247f213fc27f05d143e617d90f8a46b00f410f52339c82479c0af8027070a00942dc80b518a948660fd823f205e030c2f49219185d48c61909226a45f446c916c58f048148ae122823f0b2a48a60349120a44b345c2fd85ff244a3432913c6b70675489633f91b4a4471bf40b152218666024290ccff922b1484685d9143828e450a903c4530d0d4776196900a9a2f175c68b5163865a1804852911aa283052c157513189ba0f6c3444e8b82aa1242438d1631e5e0734039849482c303f40b0486f89d245022e2c2f10d0d170e4a390ab146d02468eb825b24320c1433d886f0122176c2e18bbf0d22484490786390c7e208c4108d0d240a3a2a2e1c5db04b60c1433d83130b86483c8388a0303f61cc417789550442011c86086fd1c821cf48ee83348b87176c12a83051e56481c0cf921f044244c40c881ff10e2167c8cc416181460582297c5c50a5e170a90fc5db18b917262e48eb6a43b044c146521b833e088a90cc091182d18163029080a42f243c0124237864e056c09b8c6305d208dc3e6513183f60c148985215a2262552909d013211547360d2828ca14b0cbc30282411a4b16646cf486f81224854692921310de473485252158cfa19ec60d51cf837a318a8e6c4a51c813496437809124263494852d1cf0d0a0602692d0a51a4a306a852c1fb0d0a1804852913b239a4522909c091242534962ed8d24a42730643578c16a4230954838910715fe0c0c81c920f860a067c2ed90c718ba48360878286a073176481c520b8bba0882437c86f220d4826177895490df024418192090302) (ReplayFast.packedGroup 6 0x3fec3c6933782e6039428c532fa65e372c0738e2ca66b33bc2475333840a16da970d2e1266203b46e55331a5c23ab2997c0df01c636ea996c4c3096a11a2971d2e30fbd31ee63d8518a27344e43c5532b89ee4532994c2d505960a22969c18d25a5476e181822123b60892993c3130ef94c9616e826122354c8e17d8a6ca1ef02e40d490f724750436220810ca5fb099497e495982b62562990c5db241d4c7e4098255101d4c7636f81bea6370bbc0b352d383220882492d2d304b62492379c4450de528c612a8a30a63304fc9235317842608447325315885a10ac5d950598b3e4162989c5690ada0a22988c56b06e54c3e32b8ba0a61b02b45c5530b9322126c4ca4db39b6603ac6f75309982a126c6055307860a466434b4c7d89ee31f2982c4ed07f94bd60c692f4a607096412a88308bcf25144cb85bf12fd0436131810c8a9f15042a785e68de7098c379530180860dc297fc64305114bf631d906ea5f70b5483742858ea6119c1428464a5f310ac5bc50a78606429a97bcb8719b229aa8e0c04523814bd60c781f48ae315c41b652cf92e64b3c49952f38656197c95052f180d6010404552ef8e0e05c28bcc4f922f205c2976c04123e528be2ba8644927324e451752eb835615a462852c7a58e2e82974c13909214b9e036806f248d249612c8924a5cb13542698be4937b093c56449a7934e26f2971c7390a314b8607180e51c1928be49e824f12a126f64de8253049e26aa4deca2f04ae26f296fc5450a72191291fc18d032648fa96ec06d00ca056296dc19f03e94b6696c825504b6249a96cc95104a624aa91fc5530a8248fa49cc25904aa24e296bc4f906224b5628c870702e54b4e495825712794b465cd84a116f94b3e15d8968a59b0c642f852cb8b021ed2964c4d509a613445ec52c789362e6a8bdc4f9062245ea962c28b0c3e476651b91d8934f096412a825b134d4b0e2798480a58315442a38670a57f444c69f52ad802e002c08b4a2b8aa214fc32542b982b60ae40bc49ef85f61bf48008c431456028c95642b981f20ba2152c2b913c6274c15b89ee81f30a9407c527d801a49f295ec00d0016034a826d013209a133295dc2bd174903e607c826ca573069404281f484db189c136416985e6136c0b45273826249ca230c461225542ae18d90aaa56f143c87952b585e21a225dfc44309991cbe1838bbe8543097c18692550e5e0a8290ad2151c41052600f801902914ace18382e8a4bb49343845009a4ba4022958cf2b0bca1a8c3318d8921251ea600e801701a91c9639287a8a55f0bfc19d52ad8b72088a955c6230c8d4aa62b78404a54f199c87952a5860e17949228f2aa547176c922869084f30c8417f8278a5132e949448b6ea54309a4156529f837a0c9c90c529d837a4a6e193902e853f097c14f529997de03ac0768dbca52f3acc830c0e31c292fbe73480e71c290a7e15b829e825b007400780b882533fec3eb9060800f13f42808bee800b1e84003812d000a04a294ac13709da056c287843d21e619a426683cd21254a4e92d902b19e51f8617d87db0fc2360e9268d82a5230f1420f8416a51f068405a8222a51b03540bc528b807a02e2944c2b716714a1e328850f027243ca5b8c30d06262dc2682c347069648346825285859e132a941c1370f994a0630f866c87c7137c1f1527f8b1a155a0cac62b032949f600580d495ff0ca457f527b8c3e465c3365279864e06f493c870f0fbe333c8ac86510bd23c4293cc31d0a0a06fc0b880c3023249d693a8c70a4ef090493ac2dd1975493617d924ca4e7099c65d4103818631c207fc0ff02061b4a938c1c7047d49be0fd902324db0884935c04724d315b40d852679ff606fa932d113037d09e60fd90290fb61c248304195832a09e2931c56d0445474e21891d2a4c3450c2619098a4bf163c8774f17a0123c5c92ec2770f2d496e17984db020a059213dc4e1020a09ea92cc6fd24af1cf492ac30d066940a617d84e10dfa40048145061863a418269fc3151a7d40a662190290d11494e37e8164a4a3013c743524d8dfa400480482750f2d2c2e2b4864685730ae458582bd16910ae615c82bb16294926190833a8d17138417d868b188549161128221008e39c2920c01f002202e291ec34d068e119291dc047008a0a1a6cdc6af0d0923965b78c190cae303a301c6031b35024604888e4a4433ab473180dd1c19012e145804b0511487e0bb901323853e0e3378f82a41b008400980b6995306949064317862e32a437d52178a0a0c740b8520f860a19042758696a3ff444c6564c2f82ae47ba0dfc31d185d02460488321037e0c1492451fb89d21014261846ca3df441c0208286a36315b42b4828c9fff090412182011ffd46862f480c3048546462a585430ce145d621e914386c241420d6c1ad051944be0398242a22306440c78240a21b0804069510ba2b20c74282910a8997091426582408293034c0a45107850e28dc0d74a9f80ca42f24cfc1c1048526763409110931310f4274836108c9244e3eb899f0cf20c547fd87d7185e0a6c06181d303ee09120a3d211048505060a38141004924467f38073047d06fe0df88e48f4709848e741bf837e098417e809106420cec35b921f04ae2a7c48889131446306c0de8cbb23fe26743d1898902ea0504145828918e2012c8974a9f85fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3a3a7c2ad03c6276201fc03f0ada0ddc01786810cfe12fc16d867d05c213140c6886d0ca2123c3a78d3303d628a450e88290cae155c4f2858f05591d3e436803f097e0ddc2628651091e00bc23b907f0e9e40ec55d8c3719da349a61bc02f007e21b425f8377098a1944247856d129e11dc69c8abb83d62872436c03f046621b41bb867f097e19f42628d550b161e6c63f8d0a90db131425b856d129e119401f8377046600bc34082e50cfe0b4c25f82db0cfa063455d858b0f36155c307861704820cec61b886d1a3e31fe0f087bc986f34540f0931e90db113c40e825310d92aee30b8dae880f131425b8465097e0ddc2478d9d1a9a362c2038052929f00bc33f867b1faa4314322489d846226fa01fd27f0ada0ddc017868105ca19fc25f82db098a01041df860f25da022c033937d049201fc2c5803e880f113c23b8c0284670e5411984071e5a22744a78617106d253e4a7839f073635124a7cc3d072e30d244ec233072a101c796937f187242cc6a04895805e132425b83ff06ba0ff2209c8951872357c1d48d62880f101c2098f1d072a00bc2b685a70b12162c2c7823326fe0b6c17082ad112a35b444e8d2a912b225461e839d188122561cf83a11aed104e017840706ba08cc9bf84c9096e0ff430b8894880f00bc26484b7080e1d4c1ff86150809101e17282d3186d08ce16d916900ca12fc033817900d2006c9bf868105ca19fc170818d0466324c6878cd50ada155c11f858b045e0ad46b6829d1576031c4a74233a2d20b6c03284bf00ce01a49bf802f05ca131411f933b0b16162401fc49905b60b8415a84bf02f200fc6668cdb19a231fc117841303be270a01fc03f190a32242038c9e807f00fc6838d211a3a11fc14c8233157900fe01f8d371b52101e0ef847f080d4cee8b4801b0d0219fc0c6856d0aad45a60178041072a022a87fd0ff22d2358c1cb8d76a2d30e8c1cc8d5ea1ff35046a2839d1a9103fe07f8536a1731a0433f8349267500be0f7802e855319fc33e8599055219d2578c67f0cfa166433548938cfe19f4578486180e20352423c68105ca0b6c33e85931fda08fc30347bd8cfe19f4335866d08e20a4c3de402f8b3e00ba078d16916f9015e2948d76805f06342b68c311126218407881f30d0219fc2bc8557108e3504017805721670e946af8c4b8c2e35ca02bc1d70cfe19f46258d0f1ada42e439190e500ad211e423839b1fd316944614c4b8cd604fc33647bd8f7a42ca423c1d70cfe19f4685858718963554335866d08e20a4c9c1908521fe211a625cd0b03ae42e4391875520fe3522449c86103e606342b6859f0af230d41a78c31187230b4340867f0aae224c62593830b0e018c0eb867f0cfa19ac7f4866c912730b416d82e10ca20a5c15693810b4a224a9c0cc39072e30f493fc617189d30c6340867f069249fa430c8611a4e167c2bc486183e630c49bf8d2b073606342b6859f1a0e1a04172867f05b6155c9c082411a6e08c443053818c1a34f2430c5a510c14dfe340867f031a0d242b6927e81e3167c078489d85ca0b6c1208d0f1ad20a5c9bf48959ae620de6ad839b189d03c60c682e105b60aac0f9856d27021a0433f85790aae0d2417082db0556075c0788c311a0e33446998d2b106e349a078c4bf098a0d2424c80f1199a343c68a8d2108ee0a6444a40f186924e0c44e8cdd19ae03c466a489d852a227241bc02f106d4e0e9c18c411ac60e6c6a45383a70630d41d08d40a7070e641d38c38a7031a0433f84bf0cfa162c33a91ab0aad4dfe1188abe8af31a0433f818d068e15e42ab46bf86021afa721c2131c854df6034804103da022a31ac5752005158622785610c694dee2ee8618876713e41d95379818e109496b53738f3a1e5a29ac1db0a69054e235843d02a61194258912ca6e34dc49b98e0a8e2b1c5476c537785be0b64155487d852a21f29bad37526ee3efc1cf8fd0a6ef0e841d48fb6a6eb387c70a839d1c153c5678a8fb71f220e8c7df53739f220e9c7df5371a6e2387c1cd8fa6a6e30e641d08e029e2b3c547d383971fa13c561bb839d1e290b0614a82c0a6df39a406f8eb2a167161c859536d9ee20e647b4536b9ed60e647b24f159f3a0e647db47b984261b8a0cdc7b903353c3e78a8f0f089e3c4a9b4c49b18d54b8e27b92e3229937ce6f5844f1be53d4e27184649e9b3d4c1cc8f4ca6cf130c25a8464a6cb12c423253638a0e44b29b0c4bb0a554d7e99e8c3298f713dc63d535d89d211929adc0031fb609cc7bc524f85fe493a794c4e521fa14aa78fcf2907323c7a35fc6bf0d25400e27190029da70984769535986021af481c53578b1a0e2a2e6c5cd1d6d4d562ef863d0d2d1f7606587dca6a70bcc0b24bf989be2fe23d3c02d0f4d4c8e1779322800f13dc003412f821604ba6aec2031ab91f3e18d87cea6a30b8c01385b905a2089262dd11118b5101e08c8406876713541d947fb85de1fea89cc4f72272145a9a7c2891e020a1a17cc2f90d0d4d3627b84f9126d4c8e17b93228ff71fec0b346f382121bca9a5c4f709f213cc4cc43758aea0dd2966c0c5259940ae8158740a6931bf462180a3060608949a3c2dd199547a606291e8a68b4bd42d3534381c6037c0728db8a6831e3428c533f81da03ac6d8533d802a002c05b52efa5de146299dc59b0aad4ce627c86fb0dfa) (ReplayFast.packedGroup 6 0x1afc46780ad086a31947348c670a46404a28fc34b069a31a4731851f1cdd15862b086cf121d1e461a3834d20a216b43c846cf8d7e138436787bb11aa230c1a3878d0dfa40046218c1f014616e421884008f771d543dd878d0f7b1bf48008c4307ba307a3ddc6bf09c21b3a3dbc0ad21d11ece6b0878c8f2313a491e47558d7e0ec4270890f0eaa1e42367c6cf0a311d5605187550d7e0ec448780ad0f6519d633a88ce8f6713841a388d511d2100427a85b90a321ddc60f47558eaa1afc1d8890f09c21e461a4834d18861bf43c6851909e213e427984f50ff24ba44714755815a230c21888d487631d54294852507611d561a38f9d1a8a350c3a6446d885e11b235fc6bf11850e0e47b838311a11b3e27a88e88d7f1b3c35f475186260cd2367c0130042106c23680b911aa0d1c056857b1cb2317c29186ce8d7f1afc487446d89ca11b23a7c09111051b3e1a38e5918c21b3a3a6c5230d9f149c80946bf88360d1c35f878d0dfa40043468c43183e028c2dc840111a91afe35f841b0d9e23fc1c1868a8d9f4da448346bf88360d1c1a483c10d1611b4258815523551a3617d86fd200244c4621468b884a10ac46546758dfa40046bc89668b07143c974457b87b20f5c5ad45798dfa40044b384550f2d15861a3834d09c615842d684668ac703f48f24561868e0d347a9455d8cfa1424809446d86960d1c8cf83ff0b7210360518b5a8773113c22891e487630d1c6ab8d5b0a42404a1c1c34b068e0d342748465244a0ffc31585b901461a2a1aec349068e0ea41d08f84856b231c45e929310fd066e2b1803b0336158202ac055005a1e42124c43d23c644b211ac6411da508ce2b7868d21a501fe233913d08d1014627386be807f084c0f290a2805f165c3c34001805e000401f8d2f1aee15e4119937f0b16163c6af8d81212a3442017c02f007e1d4c028803f07723cb2028c3f307e20142029c2fb2032307a000c249007e0ef4124823500fe00fc2bc802f24a21d4c1198f2d1e7a00042ee8d668003044c224826f05a612fc17084c50516162c24785dd00a632f40008d8a849303b403f802f188a0d740758c20846b00bc01f83b125e101fe017803f01da15e42bd804f046612fc16d867d05c24dfc2c4858b0b1e08d41de8f3d01164bb403390f302f20ad4124807f081a102c64e4249976e2ef45a891fd12ed08d661c8c49185a16a420582312232416a030c4910cdd014617282d3044900fe01f80ed00a100fe028841b112a00fc119868105ca19fc169818d0ada4dfc6a08c3919ce09246b3822507ae0e0c6b4838100c208d21c1c60d1ae5092601f937f0c2635ca11ac40f192501fe03f8d6880a301449bf803f189508ae69582db05c2162c2c78d6d0e9e343a03fc0410bd208cc01782e5097e0b6c9be91f30116343c649824900ce08d45698179018e254a02ed057108d014601f937f1abd00fe01f805110da15b4028846d007e1a0433f818d00ba155c2c78d1103be34ba02ec02f002617d4028803f00ba11b444a82e505a60894697802f00360b9416d81eb03be30f46888061048a157202ec051007e18346c3405188da00bc028860d01ca328c3db8d2303be34f2028c05d00a236643098daa80a3017402880ed1891014602883d70b72017401f889504661a04172867f05a606342b68ce70702103464e822500c30104861405d807e2254028840b0d0219fc0c6856d00ba23a42ab405d8816163c2b682330d020b9433f82db031a16741c083d707b2017468c824104622b4a02ec02f103d01460288d4d0c26356a028c03f1a8a08ac6a8840b045635442bf803f00ba15b46a28895046600bc340867f031a0e0403f83db0f6631843aa809720b60e0c685805100c2163c8778cd3026e034a115c05d005e1edc685846d03be349a03fc56d007e2254119802f0d0219fc0c6838100fe15ec2c4858f1aa2342c2d4911680ff1a0433f867b0aae01fc47685bb1ab618346a8857f0bee08ac118855d1a150e065d788cb13b1017601f8d4504663234206805d0cea1d4202ec05d0cfe19f41c183810af6160c238866b1aa919d639a874d1aa218346ad446d88da00fc119802f031a15b433a8d450d0219fc40a85570b12354420589f68ceb3514340867f0b3a356c2ab860d1aa2102c40d446d807e225401786cf157615b433a80fd007e08cc017818d08da431433f867b0c8911b607e86810cfe12dc262846d1afe253c22a881d13b11b3e01f86cf10da35ea367c6cf0cea03f4862803f112a08cc01787bd186e11544fc881d0f761a0433f818d0ae627623dec02f07b227fc22a8d9d0c121efa029c67d0e8e014a33ac02f096e131433a8fd508ca1ef261bc02f1b3a0d746394abb87ae28124ecc59d0aad253e4fc844f1aed1ef63de8675007e00bc7ea8d7f1aee113c50a486d8c26361a3dec02f0cea3f543de83d707b21eec40fc35d0c2631e23ddc56d046600bc340867f031a367440f85570b1e162468c87bb1b31207e40e844f1b151efe6d3840b13f91ef6017803f112a281233accb9007e08cc017818d0ada0ddc25f84c50cea123c6628477143919d633a83770d0219fc25f84c50f7e12446778cab0b161ef23dfc81f0b16155a33ac67f0cfa11c423c8ca519de32ac43687bf0526162c33a486d996a19fc33e840b1982164433546cf8aee253a000c4770002)) (q (ReplayFast.packedGroup 6 0xa32346c2fd228d19d678681e11bbd160623f8efc8aff405c0b2446d9f3a0f7473443c9863e0aaa1d8c19f051902c645c80b1107d0e0e21288ec86bb0c4c63e434d815a38aa1a5d291208a1bea19ec325067509463c6900119e506ee215851881b319449954023804605fc4584023804610d406c86b50a1200ac2d2803908da459412840d981b206ec27382c1807e246a0ddc03f1236008c21a8349068e0f042d28547003644d435d852b058218240dd858104864484193824505ba0b3c3498c2f145506ee0118349068e10d40dd83c085831aec0118349068e10d41e0853f0aa240f43478157060a0cf432540db86960d1c8b840d98a9a151c16086bb01b2181c490801b0042036c474880110f217cc0658eb88583008c2d2803f04a320b4128887a836307cc0d840d989ce19ec1a5834d01b106ee0ab833c8057139c28486b10a55008e01c82c1004600ac1d8867b08da231a015c15b0055008e01c82c1004614a465080230a52328c1d840238a4a1554011801b0026008406a903101a6487c33d81ba858300e4160846d118e44d435d852b0a161fcc41f88bb00360084069920d018e02ac71742c189ce06ee01f88c681b3056c35f40578a0e124201dc321198500e601c80d905820e7401d8057068e18347cb857f01b20b041ce803b00ae0d1c1a4839506ba4dac1c1801b0026022c3e281d702aa055c7a48ee71d8606ec3da42c1868e00ec1a4839506ba00e47b183830036004c3068f8b01161f140eb815502ae3d1c7728ec103764b2a01dc0d906ba0e5400d801307320e8c02b803b0115015e30b803986ba0e5400d80130116036402b83c903ae03641ae8349068e19d47c8815502ae3bd476581f303e23c7c7a68271058200e233ac1d706920d1c1cc815502ae07c47768ec5192e3d321e4c349068e4db219ec347069a42220ddc0d9093e243a02bc0d9093e015c48740d986ba0d241a3868d03ae06ec36781f101b23d2c78a8f930c1a184c1e48f9f081616a419e457b89ce04ae283852a81b306ec1cb86cf01b23f241a383490ce903660dd86cf06ba1a341a381f1072e3d5437081f30af6075c3dc871301b204ac0aa8ef68dc33d9c1cb8f728d9f185c346835d03e63cec0dd86cf00c6185c346861503ae0d1c7d38fdf0f721c4c06c83f70c1e3f82367c61706ba1a340f88f5e8d7f142c266433d8afe0cf22c0c01b0042449a15fce6d08fe38ea0ddc34906ba1a340dd81f11ea106ee1a48f6d0d7e1a341ae83491e460d1c7c381d7057e09647df86e30c1a05543898fbb1de203642c081ba857f05540ab8ef11d920a5401c82710e660afa35fc68d03e60d72346c35d072a006c009808a8ceb184c78a457b86920d1c3d880028af3084473543c99f960e5c7d0435d87920d722afc50d09990d761ae855e87630d2c1a683b08abf0d241a3855f1bfa381c1cb8e0c8abf0d241a3874f06920d1c7c9839b1f59157627c831525dd00fe35f803f00af0e0c1a4834700ae1574370841b0a521efc1cc8d6e80af0e0c1a4834721fe106c2948057073235ca2aec34906960d1c1a6874d1e2a0ec6292852109990e0e1a4834b068e0d341d8841b1e2a149c29190ff0dc2133219ec06304621bd41fb403f867a1a341c1855d0d7e00ec216890e80770d741a483471e2a075c7c281f303e23dac0018f4f007615942af8fb10b02184c7d7803f0e2603640dd81551ddd157e1a483470c1a3c522aec6bf06ba0d241a38f1503ae0e741cc81f303e2000c7a480630aba18347cb455d868e15743098f948abb0fdc38f906d0e92004c1a380210abe084c2d481990b8239541ea80b886bb0d741a483470ea90e0e35f8579085a1b3c2bc857b067a15741c145798d9e0cf44878347094e1e3437e90010af21ef46218c1f014616e420086748d9f0cf41a38f9306920d1c7c3868d067a1afc1cf81d706920d1c78a8dfd03e23d2c03185870c1a184c7d08f9f081608c43cf83f68d1b1afc1ca801b0026022c19e86bf06920d1c34686cf0eab1d546fc839d1bf51d561d183991c091b3e70683490d9e0e5c70346cf868e37f2346c33d0d7e0d241a386cf0d1a1e341ae84a70e9f0e941cf8f8686bb0e9c1ae468d8d7e0d1c37e90010d1a310c60f80a30b72100403e88168d9f1afc03e88228d1b1afc1a3868d0f7a0d747c943c986920d1c30b9370877340ac66c433d867a0ee43c888fe87731afc1ca843686f706240c582c8867b0cf420d86bf0aba1284253878d252622048008c1f0b721bf4696934910950cf620d86bf0aba1284253878d0dfa259c8008797089a18bc0808c430062307c3c787590f160ee494984e10cee0cf427a875d078a0f1c1e486cf0e9e1f8c8c585c10f421b14073837b07551d3e8008c1f0b721bf462180a30e62462c42a46cf8d7e157425084f525261b3c42e841b094e1e348008c1f0b72462c9a488328d9f1afc2ae84a1077215542a685470a7e154485b834701923a921dcd293083615e41dc878d094e1d3a35fc6cf0ac211b447b855da5261d3a28fc44b0eb911b6461846d0ac21d5435f8013004202e428f855d0772233c05684350a4e39a22aec5250a4e3f4228fc0130042230c23680b90eaa1afc3dd857907721c2428f80ad00ae1efc809855d0a16236c46587f5102b031c0df47bf9aea14a46c8405780ae36523ddc0130042230c23680b90ac2) (ReplayFast.packedGroup 6 0xb94169822119f202bc6248d8d1afa0aa41d489ac86bf35140768c34852f07640f38c2c8497131425f848f00020b9416982db0c1a184c30b82410442092c6888d151a4234741ce840b08ee2eda125c29704960aa411889bf13860de44e342a9800233e41098d98849700040ec824b19e2000c67e8477073a2b5a14bc001052e07646788cf919fa11dc1188a34852f26c44d683791369066e2c5866a833334f40008d030332313c0f482d305c236541dd8daf052e36b414482730c3a2c74443871d03360e846918d5b1ae615ac85c429780260eec6d78199189e34f46ca80011a0607a401686810cfe15a414b85571862163c6b9835f1a450a5e1dd8daf0332313c69e8d9505520004681818f1a460a5c38e889104e20e9c6638f011ab50eee21082a98552063c1dd8d73217234f40008d030332313c0f4802d0ad215ac6d68d5b1db21c6c3a58ced1b290eee00982a9031e066469e80011a061a04172867f05a60b842c785570ad215ac2b393131b5a20dc6d2822104e6084c51f42a9852634f40008d030332313c0f482db05c2348c15682ab091a35cc842872321ca1e9c6ca41999a7a0b9425f82db05c213140cc806500d201ac0338ca3047e348c6b98cdf055608bc14a84211b5e126423f8abc8333066469190571b2a12fc2628d730776109c154848f03e233ba154cd951ae60eec21380011a0634f40f282a91b5e11dc0f889fa884f35cc6ca8d3d0002340c16984bf05c2131466f849108f2055c663828704e22c6a1ddc013031e1a0433f83991ab6163c2b58556833336540008d031a7a07940aa8cdf077635cc84b85350e3e41b40cc43bb85b60b840da82ab112612fc2628493071906660008d03073a0e646c38d5b1e3a0eec63c81991b49108633f867d246d0f6629c866a870310947f7434986220bbc26b933902cd0d1e21e84648657004c19381fb04c239048f3815f26a248ec01292e724e10c8e16e82cf050d013e02787530e623a1a074c01301d2311a160c2c10646398c1eb8e5686470f6c1ee8f9285833f2473583d91f3d0ad63e78ff9203d00e60aa8494802700e4009825b1fd220a2009c013116102fe26b8c8f0d7202c205dc5090d4902c61778750815f079c624402386561aaa010c3250f7d006e190902e8027004c057817f121e0ad40bd87550fe21eec855870f0fbe1f3c3cf40138026008c00d802108da432a057c0130042176c9ac86bd0e9a1ccc17f90f71d0a0cea01fc4f7037500ce3598f34802705fc48784d7002605fc487817b0fda461c3fc401382f6004c20d817f121e00cc15a80ae8067004c20d817f121e13e428c878d0dfa1e2c7fd8033215600fc1908ffb037e030c0118547003604a412182dd15424482057c85b100e13e48c1403fa2ee20ca019c03f015e0c8c0bf890f0026106c01940af82fe004c35e87b10b4a10da01fc013083605fc487817b007e0cec1808032807f004c20d817f121e1af4019c75509f2135c01f91810f69004e00993590581004e0bf890f070210841c085470a7e169c1a3842700263e541a48faf070200cc0f880ae8067109c0098f75068e3e5405880030aca075c0118fd306923ebc7ab8063017608c41fb871f20da00cc73290cd1d5e090c63a40bb83ea02c6213801306923ebc1a38f950702339c057ce0f073602ba009c3810c2600e40098021017e02c473440af917220fc0098021017602ba213c5b90702008c30c86bd0072109a2a6c4f723150e0616086bd00260e0429f85a5035e000c0098021017e46f47344381872a05fc48785550a9a14fc2a8842508560e0236ac31b0be6032438b468b800233c4674844f19f511b60bd80d2884f22e441f85bf118d105e36a86888707000410f40db9e0a07846eb402381b6008c48740db8bd20e0c20b84d7264e17a406d8383082e109c26b88a309ee1df428c82c30f65109e20b838301b617a43de44218842232c21388ba8843107421088b8882f036c34543838c1a0ad406d88db0706107447843838bd20ad406d88db11e20f143f984d30a321e2c822841707060d1c3048fd708da4184010928a8fe70ad427a88f087070ad449085e901b6106c3de80db08360ad42f483828fd3084c723438391aa22c41c189208f7b05ec3de438389a64c9a06dc38301b618443d84383856a0e0c2f487f109ae00fc3be87e9063a05ec3aa43838836036c01f83828fe300fc49147e9916a4c9c49147e380020b9416982208f7f0c0491947bd89ae13dc3be851905860c743c68d610fe91eee01f887a8d9f0cbc36747b98d720cd23dad18d10b11ec63978d048ac3107428c42b585821abc15a83330a2606046368561027204dc960479f807e23b23c8c2fd24090ad600d8021056a1e44069879f0f621fa43da82530fe11ec6010801b01a61ed43d8886904a6206a3d8c01b0042034c3da87b1101e407c38486fd231a202c17f92048f6b0c9436782cf24091ec690282ff04ae094c419479f8f22008400d80d3056a204c129885f0c02204c8a4825710751e460bd88b0856b0ad445845618036008428883311b364a3215ac5a5240a0bf41808039056a15844634773a4860aaa3aac03f10091d3e1948d288e9b0c1c2ed86908e930c1c88a40db89da036a22cd25b0ee61162399c53f0aa2191c32586f589d61b8635e85db22bd1b3e30082448d7f1af43c246b1835e))) (q (q (ReplayFast.packedGroup 6 0x204240bc50922d50ce60c78193031a491c165833890231ad4659480d89aa1712404d00706691fae0df91a122b11fa630082408fcf03f4801477389ee1a7a00cc01904b2214a00cc8ad00320c8443a824f10a5153e38487ca852f10c479c401980321dcc42980590a82154c33d86470992004400f80b7052e02ac2a78c73086242641d9477380320b4c33d86758326063419cc287022648fa00cc1910326006418086748033214c3b9833900321f9c0c682150fd11f9e008801f016d1dce0c881930ceb20d417443b3922e0ecc44343c9906619d21d9c63311f50066013902500324bd41d9817b10350ece404824f101a05ec0a4401985fa0ecc00880190116007c05b83bf02ae05540bf817b0792206c40b882b102220843f3883718860c5427c80e523390ece3f582fd05d606343b980eb000608440bf817b07651dce008801f016e063c0c9818d01121dcc0bf815502ae20dc41cc90b085a22fa41bc18f031a000c7248e4d1c7220dc71847eb8022007c05b82fd05d6063c0c9818d083618540aa81570ee605fc0bd87eb1c8a392c7278e3d106e38ca3f5c0ab0767215c42783b30fd520de138887c906b004400c801f016e311a419c1e703b237a2299c2ff002206440c6801f0a664b4a418c2b713de495a416d0010dfa0bd49268f168793063c0c983c8905313f48a689ef0fb509ee12f827a904710bc295481f89ce32cc21985d9228914b62968b531e45207616582aa9037095c12d8253107220c41908148902f02ac40445c78b8e205c35584b1097a40f416785b6902f0b2c16b903d096a16da22fc55708bd203e33187be8e4302140d081f48d5b180435645b18c821c8216fd343267e37240738e2a8037006c9a8880f0642479c0fd82fd05be48ec2aa860d0675006e407832123ce07ec17e9025215e006c2d88ff50356011c29a85548b630c8417e833b102e006c10e828d03f642bc2b785470c16206c0bd90bc8a8f09142a3823e8ae7202c7f3401b901e07ec17e8731043e20740d4857306423a3400d85b10b12161a40ec2fd06421cc419d860b1037432c037801a902f07ec40782fd0642205c8e5935105d1205e407832123ce07ec17e833b008a18342aa4813848a4444326480f85fa0b840008287051219fc33d811326261912405c015001602e2403ca5502e1201613091529003137c05687fa86970d2c4aa441989f6108c1bc84188ff30bbc3ed87df0dfa1c3c0b380df037d173610185cc8feb127c21684a68fe715a482147f1902a1c1e38383808fdb1e7c35447dd8cc619741dd47cb89f247a22bfc2ef0afe02c23dfc50d0d491ef637e900112ce403c34347bb8fba407a22cc4db020a11623dac58b0c4e0eea3d8c087010600923d3c28d0ea647ea3cfc591207a16c4203479b83f63204817475580e20e323a5c5b10b260eea399c4d10a2d00264b3800918851c8e21d84f309051c7e06383c5083e219238ec5071e111c6e30f86708027004c853471780264c1a373c01321bd1ae600991c08d2b004c958414180260502345c013252908a600982288c07004c301464d8026470a2c3c013236916160098ed48acb004c8e345578026365a2aac01318b515460098c8a8a8f004c420453f8026454229ac0131a19050e0098142898b004c82a44bf8026466a25bc013234d126600991ac891b004c8cc446d802642ea20bc0132125104e0098694880f004c84543bb8026155a012c01300490aa6831854307a50a660358ed6836301040d8427789aa13dc20b424b808a4352115c04306dd073679082af0399066615b9254815f28a449991fd13c9018625f867d098a224c030405f8cfe12dc33d84c50c8e19242ba846680b3017c0cc822b0b4619ec33f824b161608ac2b585670c1a185c02c9057015d016600082e505a6088433f84bf0cfa13149c180af0f3601646958d6319d6350481a8d6a80b3000420382a919ca30a46788cfb19d207ac02c8fea8457004c340867f0455092e00986810cfe0b4c1709313045709dc61885570b1e162c30b84130b3e092c1158c3884ef15249a2405f800219fc16984bf05b619ec17084c502aa055c143846d007a1f14155842109263c6402f8b0b04ed017e26284bf0926000417082d3050e017c246829919e2358c66b8d150776363a246c00119ca33446838d3b1a560eee1dd86e685330b6c17082ab00020a646648cd5199a33741dd80630b090a6600082991a4233f46b683bb0b0e3c6a14cc29908f62c2202fc001195e32ac6538ca5198a079402f858488db000417082d3050e066417284c9096e131410f8613052e11b42468ce108ce12642b48277147e29141a88d491aa6114c6584277800209da24cc4c5096e119c33d800105c20b4c143867f0c9a185c24c827784ee339467d8275194d126651f8835186243fa13bc7cb04e609dc657448d896e131426482e505a6000410f82e1050e066433d829708da33845418a4108ce4a4c53d446d8c2e100a213cbcb16424a4c5e1440b8b1e07c491443bb83ca0764683435f89c21fea14bc00106be0a5c67a435f8426084463742a9842629da14bc21518b102be17282db04820004169822106be02bc14b82a91aee0e9462042a9874e0e8c61e429785520eec1098297113a34621ddc4c5096e11940008ce30d1608c456a42a9898a12dc23289ad14ea0a5c34540af8002) (ReplayFast.packedGroup 6 0x3cc244ec3310cce450244cc6670d5122561a2834309f24272449cd93213922461989048900723ac2128802911f064448f476f8c024a72217c17f085e22ba3afc34506820d0c3b780c70a060b1c3af4887879a0eea441c96709c24232029d0010dfa259c029879691031aec3c2487f8a0e43ca43ec4c5004a0dac233486d80921d0a217c42f118205f4436487b88f6333a436c8e708461ffc43688e690f30e2c1c6853900160dc243ac371068d02ee35a838b221202ea401c8030ede23aa436c3110edd21a62cb907a8edf031c3b748658ca2120205dc5fd017515c61b685710aea1a3a42fc00d06e1216635d852a90930d9c8d1414b8296199c95b483b8dfa4722217c42f02fa1ffa206c361107618ac8d993670b72103484c44db8c561a242dc91b2885f10d442c84db085e00ac432442f90b22124015841b085e21a4063885e90d30c443b7885f91921ede19f83432412137c3db476f86820d0c281876e9093136c47783110a06212426d8859018e3884384870d0dfa1b6443488d90d7632cc81c85d90faa12f418291d50146223c0b489009093136c1a083430836217c47780c70edf417c71044db90b21aec436850506820d0c26d841b085e2324063876e89b721b4282831d0cf221d426d88791191136e43a88590a0a19e41a283430e5e21ec42484db211a32b243dc8750a0a0c7433c88799c421c2426d884090eb216443a872f09ce14ac28384bd097605fc43c884d04b2229a43cc361228642640ab933d232921d6469886d8a0a19e442c8345068644d443680c71092137c846917690db141433c81bf0e12137c420486986820d0c20f84148edf10543b78711037d219e1a28343095e1c440b8482389ca208a432c17f116d03861a28343095e1c44382817301c2059a42cc8650622239c28188590e123882432c17f115d217e281850511dd217614a8f5090b70f3c262475fa17e1d7a42cc9190cee138442048578a1e44b242ac2fd21610a662cb82988fb32bfc3ec48538c760eea427c64d02f1212e0fd82cd04ce0884811804700491b566038c1b25262cea254c77d09521b52423c83109bb40dc0a4403f89ba00fa420c343068a1cda41fc32722cd20ee27491e50f2e03f43e98b611c6920e69949246906f2ce46028633182d0fc61f88570906b146427b84f913451df618d84250be61df2419c5dd206520c6269803e905f11ec23b8edc8e4b1c946f881dd1e251c960ed81e31bb90fde78581e91e850d6e76e8ee308ee3b82019c3f70e4a0d6a008c01100650ece00883b288bf004422f47b180221ec23a5c0110e951f7600887dc8f3f00443cf432b80220caa017c011005d20ae0088c308e2f004438b48218022413235cc0110d71154e0088552828300440a0456580221592114c0110451180e00886028c9b004432645578022155a314c0110c51154600885508a7f004429f4535802214d20a1c0110285131600884c4897f004425f44b7802212da24cc01109311236008848c8f0f00443c344178022105a209c0110825101e0088406877700441dd40258022009240fc11310370a5c26191429033077c0f28dd4900f16e45ad47fd860a192a3fbc2d909821aaa3f7c4d507011fb67fd87ca8fd325545f447e78dee4cd2373c1a90dcd1b16079805b0d891c56133916080ab01540f4871482c312f425d909902c2450a3f2c5690ace1a3a3dac50d0f690a8617682a0852f13a414b472389361c8a3eac6bb103d1ee60ad91dc8f6b04fc953479b80023a32095c4e30255171e35785c68327064c3da46ad85fe4922354c32f0d590d1e2718346846b0c1411a469589da4d52345c56921a5116616b8458836315b40d846758ba23622314c67b2425154668b85508acb19ec34545538d2a1cba150c2b7054115261799008846f19f411b454185aa4c9214fc2ed053d14ce27d91ec89fb159c975445985ca15921d9c50d0fba1aa2019c50d06020c94019433984d218a2019c6b30fda00ca0c8c6af2071063e12c89b880331ee428b4011803214cc00888ad04aa21d20c6c67b2565004600888ad0a660062008c01904b6004208fc2ef106100460c781910aa60634156811f00220ce42ee879b1fea17a444383b30b4a18343078b0b10724d6a1d9c82b105e208440c84e1084a4c9a19cc18d031e06449208223043e0b2c304824083b3137c3fd40db81b607640f38de0857713dc8c0411f831e064408f42ad860e22aa0a4c2f312a9047e19787e8811f0bec15d833480a718ac3f3401fa2ba14aa008c5410aa6023c3238053122e00448f280fd200623ec94988868023014c04789170a82154c32385070022063400f83b309c610f41a3900301fa259c38287d5183e16e412c885304464b4c16882d3005202e2047c675059605f40474053922e014c0a4817d102e047c0c68183055a1fdc43391e111bd0ab612a8e210fdd060e4f787088293014c40b9302823f0c44187817d0fdd03fe21d8458811f0c0c0a4930280a715242a9866b10362474189890309fa0ab427e891709c21f9418982ef030605f43fe8845100e014c404857f0ff61cec08c811f0ab63fec3eb833902e6333c8ac8887011e195432985a901fd0ab648b818f03260ac4156811905960ca433a87fd110e49740b848298dba02c240dc91d031a245c4818899196e195c3ed88290dfa34b442948118a12)) (q (ReplayFast.packedGroup 6 0x15422b1c32d0c0240bc0da868d06060b3428886a90ca2158c59a8a1b0542473c5b64563865a180481781b503f61b3c066868d06060b3428886a90ca24294444888b0bba28740fd832d239e4a3c3388813045204bc159883d0ac5222e5918a010542473c5ac48898b662fc2441ca3504aa299a43bcba104aa2be201fcbe3206e00fa2d9cbe30dfa16ca437c2f302cd21ae1c09037241106ee3e58ffb0f1613e40dd4867901642f2431c5b923ed21361b5846a907b20f459b484b9536461c5f94843946a461c573484189aa05ec27885190f1a1bf46968a98907b18cc601480f884a2fc23f6c4d506861462278c4f126961e0635b91648e4f1c9c3c046d18da21e023bbc4d50a321ddc3a0434189aa203c1a087ec904f103c5f84341884a0d0454487ff0f95203e27c83408fdb14648c2878b0fda2512401c42d23091c1e38387ca8fff444c8c647f798ba2f8a3dbc0ad015629f236fc4f90dbe1f2a2dec5bd0e6b17dc39a877e8f4b19fc83b46c58b821e943bf401180221b12004c01100111b4e00886d28eff00443bf478180221e023cfc011224514de00885368d8f004436346d180221b42364c0110d911e765f8881518290d2e28180c706951da6196815b0bba0c0c0fd8d170e6242bc3f180b50a6a479c409475ba16a03ba3a5c0eb1c5d1c462948fa688c70e04231468d83f60cb40ad867d0a221aa430090a505d240bc31382a70ce115465958a0b060615440cf85cb1a2516d681485b38f1a1fba26dc42508562f32257c41b0819118e28c84f717e5103e21284a88727136c34343498692037c07592d6868b09644de4343a0521e321a0c957049e251219fc53f10950b1e29a824485370c7433c8ffb0fae0a6c0e941d989be0c740ec83172635085e1b591fa81c31abc3a4401191ce0384008840f0662220c1a0834307264122070c345110622b448284f3093e230407088d3042e0d8448c840f00220cfc1a086af018231b41638f9081c3239c44180e1115e10743db4345881e220c26b83450686239c27a909d08c619dc357891888c7220c26b83450686224a1c9c0c3084a1da2163c591072506ee26b81ba842f0bec33b888309ae0d141a1875d0fee1bec3c587c901fa310c28c87970d12028c20d862b0b7221ba008c0110ffd038645280118022220c26b80e1112a19dc163816b10050386413888309f2135c1a2834301c2118c33b82fb095e1d6c42087110e0a1f4c3c681670f2e1a2428c80a322621e742dc82170836233445388970d6e23748b2901f10d50386070867708c7004448c40e180220d0c1a2888309ae13e43ad87d308c6038431587971231118e44184f909ae0d0c1a284af0e0a004407e87f726a6044c44540e19106135c27c8343068a12bc3888827002211ac07082c305de0bcc17d88671166222c08c868d113e34fc484843d0a1a43cc0ac8299092103862358343068a220c26b84f90eb61f4c00880e10b72307c23188d706c21eb4462843d093e2422231c343068a220c26b84f90eb61f4c2dc8c1f10821e34008846281c3220c26b84f906860d14257870502ce028c99688410f1a146420d875b0fa600443bd80e1183e235c231c56111d5038644184d709f20d0c1a284af0e0a059c05188410f1a146400883db11ae085c45080e10632218c8198d2d1085038644184d709f221043c680e10a31085e1a183451106135c27c88410f1a12bc38888b08023118c008843d09d6085c207850d07e21cfc21786930c6e16d43df880f0b6516d63cf874b091d10be28682cb05a21aac8d483b287e3143421e84eb0cf61a3c81e863d05960b441d985b50d55004600882178d5e103a008c88309ae00446c988948023220c27c84d7042e21043c680110a31085e44184f909ae0cfc1a082c51ab235c400885191b0a1e341d686fd07e23cf40b38da31a02085c21783070e5e1a443afc57506d910be441884d094220f2207c40f123d0046231816b110610bc0c08827002213b43af842b1191209e207875f11dd118e44188bf08c61d7c45b4463910613e420784d7068a0d0c482891f1186223c07e811302ca222437d86fd1ff61d7439e8d3f058e226c0b881730232030c23188af066a0af4413927510ee407c473446389d60cfc359862908c63562461c40f123e13ac17782f3115e22243208628911f220c27c816b081e135c21788c30146059c37e878d0a3206042158301111e234a461c883117e241424f88c109f2232c3ca88c29197220c45f8905093e230427c84d7068a0d0c38888c30f161d741638173018e239a461c88309ae146420d92611186234a45fc88309ae225416284f90a2e1e3437e8167058e037c2f8475f9106135c212875e914b05ec3ff440f914a220c27b84d7068a0d0c8d2878d0a321c243ed817b0ffe45640df840f11cd229644184d7068a0d0c8d2878d0702220c27b84d7068a0d0c8d2878d0a3222fc38288a501d64c6a463c4eb082e1a3a461c41d11cd22fe44184d7068a0d0c33c84f7095d0e4e827839300e21f32441c42f12191fde1a28343110518a618086b30d2516ce33e86ab0fee0b2c31484cd0b6640f22e3c5f90b8d22f621e8511092522ee23d8f8e82f3143c0a18178917307fc0fe90dc916f238424d88dc916b1f3442b8071013e193406a48b189f213541889336915b241424d88fc915717f440748a38d5e) (ReplayFast.packedGroup 6 0x233442084a911dd178679584ed24f645f4982886d0805128644886af0bc221a2213cb4124b6303219acb3f24b6302a078c6490a2603c496888a71fca3f3419a86c281e3144c07884370d9622fc4754335886e1b2c44888690f5249f408b85dd11fe02cc96e802481e304e428980f1084e0cb48248869019e033443b84c3088a009424a88fb066a1b0a213c0f10272240c4528891120221a493e84b3098623f447684a118122fac2d98bd681e304e426b80f1065a4124434887709861254328833525c6109a19ac1fb114a240430091630b6e168c3ee40f18272135c48188a51122240443480f1066a401425984c30806028c3fd49038a261b0c45f8fd09203199c46248dd91ba2b1a365c1390bba143c196904910d21b2c47f80b5109d23fe8fc822291fb4c441fe45e1860e12cc22186930bc240f2434c1390a1e4364434849091f74dd40218f1491ef02b45c348df84aa2ac245fc8bf163a237c9498bc691e3011c86148efa4122aaa441d2d11106129c3c686fd09ae23bc58b4845908a218425348ef82924d4c0828b82919b129c3c686fd24b521163c686fd119a496c42248cf89ae4c5445f88cf09ee14643c686fd04aa2b440a48aa891db0cd421688eb894e1e3437e9001116e238492d8b3c91c309546798ab0866b03c41779005066a1cf437e900111c22f046798b1c91d310ac36f48e78f1a1e5436e81ec91c71c247fd873b03d923865da8149163d237e12a8ad491bb094c4f648db91222bfc33648d985963a1246bc2ed24b60adc92c48d589422d9c2ae899091a725f42ae8b5684f70adc13d48d1a2560562467cb7f04aa2b6a466cb9d04aa2bd2444c88901660092465cdef03c23d02464c4f925a9231624a8d9f1fda1f32461ce0d01ce398a460c7b70a3122fe25088b784aa2bca459c5e7132122c612a895a915f4de457548ad833e3fd20a1c225044607f40d581a90776050c2368179088645ca453cb17175218cc5cd48a58662172c2eb87dd0766182c6cf48a18bf216da3abc4b30ead178e2db83ba8ba3178c2e883ba91132224012489f81ca037c734489b84c219a400947939d663f647db87931eb92256038849484ff000413f40a188da0282449c42d084a2ef2430c42508562f4a427c32d109d105e33d850f087a4adc42b8637099a165c336841715fe0f44430488f9ed237dc1cd8f7081bb385475980dd1cd1222e8d48674911311b43e14883885a4be243bd0571fda40ba435c50f019a193422290dc90b70954577484b9ff61f5c90b8ccf0232194424a86f70fd5211612a8ab2908709545754841965a2d8c0ccc2ed033104ce09e8132907b499c3e4482984aa2ab22f0c5e10c95209e2ed90228a870f4c2a585430cd9203e0fd821e900f0b548b047ed884a10ac5c047b7884a10ac5e747a19562103c596479d95e6103c5f545e78c662582099c133004915463118007023e0c0492485510d32001c08f86230bb61cbc26b8301255e0b5c1928221033e2f7421585e710691e6e18a86c785e6485234cc17b023d188e00386bd023d179e3c686fd02922cda2e7c5350392090a26dc5350481118e06b82de8723398c06f8eac868b47fc40a411f800e047c89a8390868306f4950411f823e303a14fc79b0485047e1a0829f023d0a5e8e9829710364cf442d4341800e0d141a0844b831a06021a0c44b060e06441a0418d9e560ab42bb83070bb2408c02381fb02b61da41968e71031a321c31185350cea0eea1a2c11f068a118c26b87b709b620c43c686fd2635136e12c8a7c88c7047c1a28699000e0c1c2ed84d709b6118c3c686fd0b9e408c051931a8b9f09549048ade868b047c00385cf068a212c6cd81808b9f001c18385db09ae136c2f382ad03f6408c02390c30d9e173a2f3c4d704aa2b7c4358ae68897209c57c411f800e112c5c2811f0bce2e8c2ec84d7060e2e3c207838115921e2c3c690231ff61bf4051881502ce25c417987691625179e357872f023d173e5ef92090dfa1e34231444b800e2e3c26b83810f161e3437e876309ea135c056895502922fe46848745078a0b1458985b90eba483c2258b98830717842e783ba800f304c003818302fe0e4614f8ba0868b0d144414183800e05fc00388771742096c1c88a1d102e26543ce87091ff6060c39d819f03da2cda2b1c4e10ff2333a278c79f0d8e1eac3d085f7242a17021c8c17d000d0d065d1825515f5001e60780070fda0d040bd84f1100e21042b1841b085a462c1c8883d0bce4c2c2068978900f180435b8841083603ac40386188ac725142b18a9a86830d0454b824f15ed0d06421817b06811fb6607800705fe20a40bd84f1101e1fb2414c00702f6135417f9205105220f62b18c149053261c4ab877d1331158e27c84d5063a4ce462180eb01be4c722a8caf904a62872003c007030107b6178924d1089001e43b800703da0a7e12c8a9883db2e7c08fca67230e2e3a003c32d1742096c2b18551143630440488313000e2cd43f092930d3e30042f4902f2252414c94e81b5019a2db4262829f023e04640f681588aa307ec196815b0aa222242ee8829251e2fc43f7878d200240a44f7880d059a068c315883d239e04bc337881320de14d2414c9d1143e282c3f7878d0f2a4934414488989aa136c231878d0f2a1bf436e8be317be2c8c2dad24d0161154613783030b6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d60ae80f4858b067c8e2901483ab3cbc0ea8494853f0a7c6e780e71c5d0a7e07180df1b790a3e0ef8de4833b1c946f340f18f4a1742065c0c715dd023e2e387dd077617f43df402f819203144c54013878a032c479400580260014289802f0a260604009843d000a0c0c0ad850f0a3e0a3c009c5130302023c16280050ed2004c07884251725004e0478013058a172419883b3053e12942d0819c894b03043078fd0853f1684968408f8a26060416287ed09ae004c002830302b6023c0fd8d17053e0cb485785350352176c5d584f70a321e348148ba8811f0b140478013000a144c2528c6c857740dc5f141ab8b3a14fa009c0050026144c15d81808287143c09c884e8027001400993210a261b0c00280130a2613bc0c040138a26004c3618673000a050c79586390c7e06ac0c0815b0b8a192c113c58b250106ae162819d002603c60788baa8287004c162808f89ae2e4c1c0878b0f1a1bf43b1880f081e2eaa009c0050a26004c0a181810b8a16840474143858a067496880130bba00141818513030222442e586a3011e15640d582271ffa050a0cec425085a2dea0a1c5dd07aa09bc10486171f92000c7e58e0d0b521704016819c8027144c3398513000a06040098142901f2b14563814b158516c627585b081bb203c06e896e901f031c0648950853f14348b241a983f60c0c398822123b6202c0d4829e829b12cc6984145829a051444447a1822645d23a2c1ff0775192e194889a8b8b04e43ab917d0bba10c490084030b8a1bcc181904911120b5c80845c983fe17222e5c8a5027223143ab917d240210c420185c58166035225bc3031a95050e00285130de606044488d9f24fa430c2fe8142894b060433e8013914a12940c0830311220cc432e866324fa476c86382dd0356004a0a1c8a50662143c1818d9f0bf2050a162c0050a260b1401784b68b5b1f743df408f8d46023a2a9c43d091e01d4879402f89d210f40178180896f144c0c08005058a10f4181815b0a1e12dc28fc1fb1a2e0cb48578535048a09048ed853f0b32166c24744b7858a0a3e002843d022604e486c8857096e01dc277828f04c2318a147c597060619b49408265051e11ac0d48e7289df10f486c813910ae165c37983031122229432e927d00e2089c23688b5035622841dd402f82b6143c445843d022604e486c90510f5a00bc42b44b7a35e022487042c58a260b140c0434986260c344b642c589ae0014181851302b60b141c0878d0dfa4c6c051834903f60cb485787691a2e408c413880f0b96151c2778001035221aa20bc6e7043d0d2626b82c5070209543c686fd2636028c904800515c6177490d825b13950b16002884305770cb40fd86f302724124326810f246a05620c1c4ed0e2d023e33a87dc800b001415d8183011e0b1426b82f307021e3437e935302ce03f48ba88f6858b023c5c942bb8306023c0c8cb9309ae0e043c686fd24b62e6a0c1c08f162d052e26b84f512aa02b41e28bf9058a147c3a2408f811e109426b814b0692262a0a5c005011e052c0c184250f6e12dc2d68bfa830710943db8841031a210a0a5c08f084a2cb206cc3070321023e2898181000a135c0c183810f161e343eb86fd2412147407e808f087a45d40a580d917cd052e26b818307021e5436e878d0dfa482404780050a3a03f48ba8b250332052c5ae408f89ae060c1c0878d0dfa4c6c05192090f2a1b74002808f24b604e415d84170aa62f5a20bc6fd24b630242da8c0a8577135c1c087950dba1e3437e925b0a1e06645b382550cce1aa4579408f89ae060c1c0878d0dfa48248008005011e105c15d45538bca13b479591971efe10c420184010f0e45f220bcb3f0c961e8215dc51d0a261b0c26b8b31167a2c942e2845308623f42047c4d703060e043c686fd000a023c183920903222c92047c89109ae0e043c686fd0a3a03f43ca86dd2002143c5988b3d11c2023c44c8b0c811f0c3404789d5011247d20c1c15b000a2cb40c182bb082e0aec5fd8bfd007e16b45e742bb89ae2fac5fe82bb24b5060e287815b000a19f44488845060e21b421e84eb099a027c2c190d90b2e0e242a9865d01aa13140c191a306ce02e4811486d908a2cb44518beb11ae2d8a422cb2d000a21040a58bfb16c616b418682b710022f3a420cbeb25262fea20bc30709d604e42ed864b082e1a5a06cc0d921b116b64c485ad22e91d265ff929317d912a64c589a30952256a39cc4d70691178629787970fa61ce42bbc7030a3114be45989a0800b144c002818081bb031456240058942001421e850f02b60164289852f027221a486c885711222bfc2cb90e10d86418c940801500160374289843701720b7a297c15b0bb613ac18387490d2e1abc09c864b082d0376274935d099a00a41f380dc800b0014250c425085a2ee2078cb9309522b32002c57725a203c409c85db02d6128444180050c2e1cba002c3d50d0608242388ef71f9217842978293000915de078864b0aed1b2e6f780e31d35192e183832d031a0ab441388f1209115de28980f109420c1c2ed86cb086e3cac8cb884124f6198446d864b0f5249f42bb811725ba089a420d1970272436424a844320f6192c824857721e91b2e07884a102720c1c2ed86cb15fe21a425984430d2e15a432546cb8bc2233c25388450f1a1e5445b86fd0dba) (ReplayFast.packedGroup 6 0xbfc050909f0072455c0bd821d0372035c1c3829f10160cfc370874d096612c4835859d2502123a0dcc0d70a2610dc1e48f61037212da10ec0d70b4a4c540eb8513086e0f240f88e8319c23c543c941b98c3208647ae821d03710f262899315086e0e1a07ac0f509290e1e1628bef24fa430a017c02f15d6031c4ad433d89ea449201cc559007107fe2d183ba8073028400282ff213e1624304833d070e181c30781ff044a088402383c9058a3a0401c433d800a0bfc050833c879307cc1624387a04e164487d433f89524b940bcc6df02f10cde18f87a4858b4a5c07680e51b9d086644f874b26dd074681e869109d6465a050c005014207ec190817b043220cc30684ca838f071c0e880e905d1086600280a10432184c0ed4219800a028430690ca83cb07240a541db83f60bfc2274027804e0e142dc8c5483a309a40e4833e8077071c01d41cf819224ba050c6170141071633e855e8143156405041ab8ace498a0c9c3870b16125205cc4b121f902860f280b9000a0bfc19b86b70d7a17840bd80a1084a1edc2ee819302aa021c04181571112111437981d10589064e2ee87e305be028c05980b50266056407e860d0b42167433a83bb0886064c1e0849509220d8432886272086198426084d705d221c410c8c51079217140b186fb0fae2fac5fd8ccf0bcd064e03b8389075e1ae426286490b8a49ac0ed879c814300140bd85e10d7a1adc19b81e501720bfc0e780870106055c0aa80a11112177422286f309ae15dc0e8878b0f1a08947fd86fd01460712050c0050172079419b85e1039e05540ab82ff0142184c945809b03fa079404390c1000a0bfc3f182e9076e125430685a10b6e064a050c083010e0e1405081d1043e089489990af0355074616e80fb08d9073e0e784b91875073e17f82df03c616842ce861303a2073c3f1846110aa49b22f0c0050d6e02e42f040a18106021c261844501421ec22f0ca0f1452103c4e541e5800a48e40f245c98a7a40b2252cffb0dfa07120f2c005017207940aa8337094a0bfc3098e83092a162c2d3853d0ada19b41108223007a0b743e282aa894b1adc00241e58c2e07920bccaeb0fe205e20e2c4d7038a12942e4881518862bb20f2c005017205ec2f084a103ca1b2a2f0c4b70b97109421689f683cb078c2c785a70ada079400143b5876a4bc411144b789ae272c36f893282f3268c36f8b048173001491c80b8829719a415840f5888619b205cc14b017203d421e80050d7a1774947808102aa055c44487ad096e45842d192aa829702e407a814b0112055421e808502ae05e4258807e82f30ec4896414b817203d400286b7087a0224042815502ae168c1b8846708d609243ab859725010516033806b225902e60028337017205e42ee85a3251e05140a586610cd20eec306867482f3185c0bc41c58f9612a20bcc0050172172c19b82df016605e4099815901fa169425087030389174627a898a838b0b7c05184d72302058a05cc0f5000a0cdc17f851301721af42d281c5086e0b7a0e2c13f00b2168c2e881c520ae44b424a84c10cc21d1415345d18b46491c15881f50c1a0aac86986131e5a08640c993670b6d02e62d28513086e168c00285cb06e2016407a843d066e0bfc16f90c1101602e4309801d03fa22b4174826d20d23f749b2848e8b97002c0d0905903e91296621886f12c5118616e81ff055e0ce633083ba8347110c19c40f58c2e03d20a5c2b1055e099c0e1888881eb001419b82ff0d7a052c2ee928f034602cc09980f508c202042e84461800a0cdc2d284a10c9503d62ee928f016604cc07a808102ae222425b916105ba0b160d8822081eb4a3c059813302b203d4956819f25b6314479781d58fe612520d1c2df044610040448f3c8297001435e86b7066e0bfc96481a3014605ec0ea813f058a01ec01e8089251643040fe809b0f4a4c5441a814b0f1613dc3eb83b1092a1944334869b0a7e168c2f485e28763415c87082b0858b184c2e541d58346001435e833705fe075401e808902aa055c94590c100b200740fe85a305d2438c3398495076209b20eac1a303aa169416241d5901607540ac872125b61182162c00502f61af496486b702324c54998883511aa1e2c46984a51ff6485c3be898a8347001435e86b705fe0b7c0bd8155058a19cc24a86610cd214fc0d142c585be0224042836f25924c541c888350f1a1bf4339849515d20b140ee8c090bc22f8c36f8adc8ce70204044906881eb02d444481d503ea000410c80f48c970b7c05180b5016605e426b81330aee05643c680fd2445068e111822503461d122e8c1570e2a222219cc6610671172e17f813f02b2011489590c7003a067c08b45c99886059c1798b408b8b1d24597444fa06623c411043f7884a10b44fb825315a5052e06580ef0dd61bb437e8763188630345f4814b17fd032e1fb80c501950fde4c780c912bd0a3e00e800f0f5205e20f4d26d0449078e46581eb051d06760ce872507ed07760ee844f08a2055c76741dd9f32055c2298ec283b707740f1819d03d2076c6f1844f1bd107a66ef844f1bb1078e0f481e31e1a3c2c2278f0683bb3c3c2e2872503ba37ca2e2cf451e86113c79f437580860dd22e0cf7303b63d522aecedb091d156606b851f82f60012277c7091ff61bf4800878b26e512964a9855d156d)) (q (ReplayFast.packedGroup 6 0x4b0c32c8536823b043c0ac40a9823a02a40bc895b05fa0cfc57983e11472113c27c84d5038e1fd428c8ad9083610ac2068ae287c313e4254918515c6106c216840d15b10cfe17e8809089e126c27c8733038f1e2c3c68ffb199634fc1308abe823b02a40bc895b159a135445740f380b603cc0b240a982f202a44ad8b03023a1afc9ac8af315c6126c57c844f06aa28e458282f7063a4854575411d89ae1af427c82fd0a2e1e2c3c68ffb0dfa1f4484f844f1a7e2afa054c1790152256c581811d15f2126c5798785046a2c148fe8abe823b2b342d88af309a222ba054c1790bce256c5818acd15f202a426984d115c6101457940a990e60c4427c851722f645e43c6805b023a04843b18771157e071c11a8b0515e619e463e913908761954329909d012616bc20885f70f561ca4364879f067e115c21580a90ab60f822f3cacd000a096451c459b827e19a4158859b09290f0e182903882f305e41e1817b159905e60bd817907862c5a2d9c657161914568c38b2e82f305ec0bc43c98f1a4da20bcc3c302f2210408f88490bce14541e4881317262ea42d98b870bba207a1e4c5e709e62e4c5d48425019216cc1e48b870f1617748228775103e2df442ac379083214cc2f484ad10a91456420811f258e135c2f384f317262ea421285b30a2a2e1c3c685dd0dfa310c051921b04a627c242ac8651b3d21260bd83c303c51e163578784908b47ec1bc834f075521060bd800503c520ce0d392fe904f310c60f80a310c520768c58a8690272e8424f8b7c82f30f0c0bd8179175513261bc8533095a4b0a0bcc31b02f2001422784c90ca21d3c2e244c989ae31f463d92c7093e106c215932116fa2e1c2068ba882f3103c0bc410d82ea0432103c4c9040d1e9e80086fd05f6310c4b38689014603f42dc87a6901f10ac8c247e388621032362c55b0d891f0e24d8b30880b0c1420241fd83fa1f0a1e1c25507862ac2202c6410b850f0e12a87e31012113c57584d707021e3437e877124124c6c57180a309da3cac2f2862b0c822bcc24d843b08ae0d3c20283c3234a179c58248099472461c57547e384aa1f8a403ca3b230e2bb23f1cb0315d61fbc3c686fd2002117c40685b90c561f44199825b189a06da3e8d18d14711ef601e90d4843313dc10c47b98d863e0a3cecd2d15191e4e8c68a8e8f03302c6568aa48efb4634551477b87022d923bbc6650cbe12643a4475589d221f23a5c1311b411d26200877b06d2221a007c00f0016053a3a2c30905d11d0602683708e7f20dc7c0472f8b12169a0e6c1cd05551cae16b82dd05551c96337864fa502165c42b4195832a1f6a2efc4eb0c6e0ed22c9c4eb0d1e186431e86370a690fc62c9906287670b3440e438784ce042c89b43418d5e171c63680c10b22231a164c33307e22ce20fbc5df0305065639582c903ee06520c5c025098a0d02047c5c70d5e062c04783b30fba18dc97d43558d5e22ac1c341c78b8e1abc1aa864f0cca071a1f8d2bb144106561838194821304240878024831710f41f841898312062c0e944fb89f645ba390d11323d11c56271846886571f8c19546e185f61ef2368c657023d1a5e34b838a8d7312fc81e46a385fe492a34dc4df2635051e2488495088643240a346978eaa164e2c98693a0ae090a079c0f300111a4608c887e88bf135495a43558d5e171c1aa853908bd071e32f8557097e071a22fc5fd08bd0df61be837f0da119ce0558a4e8c97080401245f399b2297a0cac221032a1a5a161c2c312a9179e357874d0b8e31b406085910919178610084a087070c0c0fd83830f71068616e82cf05150506051822504460b740fe81a102820aba2e2d30f169516fe93482228aef2b345d587cf1725158627984f517e5157e4ad85f3131515662128bd08aa32a148c38bd287e313ac39f83f08a3f0d3c1e044b784b626a2254c42b0eed12962ff899e89430c9c85841cb8396090a050c001014110762868780843313d454841ad89a6086208ac643022a06b21a0c4eb10910cf627a84d30ac10a0e20e833c811f1abc047427f850609fa02ac327068100b6016805486930c441a44461860e209a227c0050aa10fde0fd8c7087eb0bbc40443d1865a204a195c30306550f2626b8514876b0c1c2ed8696870f1abc2e3830506aa123425986910ba612fc3ee91be86af33645314355860a1234349433f86ae0d54368421d89ea13e44b742198eee1d042df84ab0fa1078e1278a6a838f0c1431f869082f3093c531415387a24cca050c1fb038d00e630b81e2800b00e400280a10d5900e6002817b01ae00e40a98005014205e417f8087010605540ab8889100e0cea0a9c179043a00e4050800502a617741da82ff0e5e05540ab833b249e125416a82d7044a0fcc0d882492589054e00280a1007208740bc85dd05fe427c7b082190c3202d40598e830b120fdc09985a706b215a427e815702a60cfa0bcc51f01ae147c050800505fe0b1420d84d7240a05e219fced11fa23de48c98fdb04ea114c583421d814200e4002833f02f6035c17f833b064a02240bd872f053e0b1405183f50836493c0cf821c867f001417f80a102f60cec19284a109ae05e60bc84a8843b135c2bb878b094a1e320dcc15502ae458444440398f6e028401c800522ae05ec10e82ff213e06e41c3833f0bb60efc30c4387800a) (ReplayFast.packedGroup 6 0x6be0898007005a4d340848201035e098e984930b23fa0f2a08ec11d22420b742ff810c81d3003c88382d504c611f2025c2c70a2600b483992490096044c0a884a517620b9c17287f30511012e130813b064e00b48a3909b02b228dc883875301d204fc95e899d094e18ec2e7804a894f4b7c82786170782169a252c261027607dc084448d80da44ba0f3c1e70ee111f6007814f220e4b7403986e4880b1c0c202438f8a2600b48399231058f144c0168180823b441c08e828a85674c4c2d341f782be17820d7c4d70a2e1e2c7fd87d7022a32dc0948928823b4b7c0059120822b24dc4f3876d1425043688d82450a724b7c95e86b080830c9c1308bb10276433c0e49147213628dc30f800101d21612016c02d023a05ec28990ed1b3600b408e8ffd019a0424086889d058e021402081f6821b00b408e8ffd019a042401c810d0f46021485482290c9a129c15990430ce20684852410d805a04747fe80cd021200e408690a920960a34191861f035d0436016811d1ffa033408480390cca0e3c8db810d0f6204542d343e19422461c4dd438f99ce1fcc146411d805a00e41c7811d07c21f340a8847d094a1b3c38d81a088fb00b41f087cd02a2047401c838f21520cb467789110342187c301824287c30334067810923e90e3e130813702761f348fa80cd021109261f09209176907de1919162835f429433840398a221aa2016c03903ee00b413091cf02ae04dc86781c90e9e06bc146804120960b1c29841af82ae098409b90cf03921d3c30f86f10fb20b1c140907b008609243f9402d83ee098409b90cf0392473c3a7803902f6144c361811d02b20e3c33586f10226043c29e881f035e3df470f8eff1fca3cec016839506e64dc208ec139023a0b1a148cb69196e30320fbc47d02f60cb414891cd058e19bc0fb92fd243a04340d381ef0e510b1e3798142852311f419682910c8618ec246810d058e129e8db8229004a02048d742c784020b1a246c113065a02140d291f506460b1a0fbc561023e135c0fb447d88fa12340bd87d0891b1094507447d82f61f4426b865d09dd0a4601c817b09ae4b7c148811f0ac207de40f85170f161e343eb86fd03ed101626b865d0a310a46196850f0272412437980cd019e050c084828120f603d2140c08702b100e633d83050072098409b813b12b2433c10081c9021212320c1cb8b196e2d0a01cc17b00720a0408f866f09e618fc148881f080a05ec01c82810cde0a4440f818285230cb4907864105224bf465f85d3021a0b742a3418380720a04253878d0dfa05ec08f81830f010a06196850f02724124379884f021e02148fa403982f600e41e18280880b10ac212918b14f10f0e3bf87ec850300e40bd847d023e13cc26b85190f1a197437e825b25ed060e3c587d7030507de3c08183996e0f2a01cc17b08fa047c27983050b8613b420285d90c56207c01c841b03ee060c1a7840107fa4cf41e780b7007a0d3c20d91950a9907de212881c830713449b4843b0f8100e60bd847d080a207c2ec83050b8618e40fb85350b9a060c1e1866f023e19cc01c815502ae47bc14086171f9e3bdc001847f0b820e3c7d6481f823e4b1c24d880984b22a4a339c673031e4b1a3bfc42b084a096453c447d88fa0cb482480cf019a042437985b1027205ec0ac87b1262a1dfc3e8c25704b629aa277c519070213ba3bfc673031e4b42339c65d094d00e62c780388cbb1e3437e918d137111f60fb83050b8618e429a832d2092033c0668109027211f4908824105ba30bc0ac447d860a170c31c81f70a6a17341dd832d2092033c06681090272056424a91ef05ba4172208c0ad0ce50f2e52c918716c5024e28b878b1ff61e3418e913918fa06fc90b837b0b5215f4329847d0efe427420880930795143630084e90a1a420432e8663093235743ee864306d2411a3cfc7f114a116668bb894c82c7135c8c481628943166424a41f78a7214ec0fb428984c2128400082888f27494c3c6456189ee1582086c10d0c991e167e88efb08f23eda3b8ce1d1ba611fc7034733896644fa394c243047e162422c472185ba0b3c38bd31323710a1625882848c97192c7f347079dee11fc7d641cb8bfe072a369c2dd10661162364c2fd0c1a43c412182dd0406163c98983ba8c7f0c142ec85c309da18fc31c85350b9a167c38b404b8096045442946599f4a11fc774448d865a056c4ce848d05151536216842511261534539423b84763494877454f81be038c6db44ef89ee284a07ac0f50921134e17e9248895330348fe8b6883c7113c25481e3067e05e400382fd26b2135c902934b09a647a447487091a9e29f2269c945101e25fa254c1e3095205e419f81bb09a600143c8853709ee203c01f894a89a70d5400284d30f1a1bf466c894889a7134c215883489530cfc32c81e302f21e44254800509de1542254c00506324d64254843d09d21e8426b86d3056a1b24370854e8da7032c44988c88d9313e4390879289534d6400284d70d9212a436982b517d51b4e3838bfc8d93093c55144a989f212a43e5465983c60cfc0bc87910cb1179e2f3894a8cb3268c2f9c40f1315179e8c3898c8a6f26941dc894c89df0ad45e744a985f613ba0f1c33f04aa0cfc22781e288af1354268899287c317cc5bc433f81522ac20e3c49b08760404316837d0da6))) (q (q (ReplayFast.packedGroup 6 0x662016c4590b6d00260848041005a09bc00481e302f2012c4d083b9130213cc083404b84de016c020c4d704de00240f180a9008209bc00481e301e6127c08480a9063200b4089844909e6046455182fb00961e5a08cca770c5623a468d8a8081e7135c079410984de0024054824f021209bc00480a904aa29aa084c6bf005903ce1378009259a02a202dc00902f22522020c7ff23c100b6137800903c613cc2388179005a4c2c191402d84de002405481e309ae00b426b8289259900b623882c72599002602d825901e60024020802d0212001c279805b101e2604083d18b0207127c4d087e312f503ce02085b1087a0024089802d00b603cc17387ac81e7002401680f3082225ca079c05b008216c4004802d01e613dc29b898481e7203c4c0405b801208e2025c7c90fa63fec36d81711ff619dc0b9818901e500260168513020e00b4289818109ae104419082fd021204640038009009613e4020811300b61bec3e4877d05f218ac90e828b0342069c132853503de090202dc1131ff6016c0818d3f16e9046601685130302135c020843d0232002402584f90226146408d811d0f920be4315921d08d61eb42d28f2c823b104402580410226016c43091751125046e020810908090466004878d0dfa463202dc32105fa1f5c7fd81290fd6070410e4009821213e402084d70012146428b841b00b6001c24f8aa314ee10ac2068a8080b7012c08e82628013012c08484f90f163fec004800700b6040e1308327037a49cc09d82ab2572009408c8201020605ba02dcd3f14b100263c686fd0212135c025826f0082044c08e8aa300121434208845680131e3437e878b1ff613e422481af062a05c40b9885100b6046c004445794da2f8c530421d8da618ec0d041e792d6269465b8996835f1e7c52e40418212010208ec32708ad03a617d86fd2002481c0b2404183ce11f426b804101d206bc08e80070642115c10e40e988fa1ce407484a10f224b1a250d187083a2e4a074c47d008200b42509309000e49e407444a1808211f48c3873909ae45dc37d8b930642115c17b8bfd12260f2a23ec02d12920e3e8c3898a83cf0e3c27c918b03cd115e0de931883cf135c1c784f90a2e1e340f382fd1546332c130826288231adc26941e7871e13e408e825903cd0e3e01685d10647462c4a442c7835e2a6208ec73914d5012e08480410226047419182c700964744315838f000e477c202c4f9230a10b48c39185177610ac3d08bd0871f477c3be92bf16e50c8e08e8041022600b48e882e78c56477c2f3411d823a0b1c0258262823b010401684d712960474086c78d0702250a020c10d058e012c13180410527461c5fd404180820434163804b04c60a2400391870f3a1bec20e884b17f90a2624d827fa30e2faa131c4d7043b296418a810f151906be24d8a9280970bf40d7804a821b00b44a48257126501060208113021a012c016821d05fa47bc130827f09f2098c8c58a5b062a186c547426389f2135428b878d02260bf48f7826105ba0c8413183150be2030c9154263a0021bf4621879704c6104213fc02d04fe24d412b894a84ff0104089823917aa474211cc02d1291047637e900118861e5c131811c843b135c10e84f90472462c27c85170f1a400437e8be30f2e2984131c62b0f4d087649e821d231508e68c58a6c8083010427c810d0096079c11c82fd185e135c18a85f101860a4c19082dd245508e619082fd09f2135c28b878b231629641308aa123de2a9433e84a483cf462c53541af84c230ba020c04b021a0104003802d124a0bf4190833b02aa055c8f782dd04c20994805922b050a09048648495076e3fb2020c02d08ae13cc28b878b0f1a1f5c37e802d08ae25cc17e832106761adc2cc815502ae32dc0208968821b04340ce84d726f1067612d825913610436199810c823b02b40558940822b47f45d5410f884a031c464410d805a2492025c04b0213144c016907324960602074d3092616126c8fe8b6680970b1c190804b0a2600b4839838f2492045407480fd0226043c0a8810d04fe1834173824315d22254084410d871e00b43378007021a1bdc13181e70bea14b2086c02d0c1a17d4173819d0c564c2c24d91e50951042619081090402183491740e9a0e64924190815901d204f408691d10c8618ec29a86c906424af40699107040248b42a0410d823a1834086910d048504561638513005a41cc924832100960e3c26b83e1022a1bcc0d78113021e054411c864b267a09fc14482de84ff1bdc24a8ae9242214f48dd423982a2044c289802d20e6092c13f806f00e2125457482e70bfe409c11c80f5098242ba173c72104810a269a6841b0c22146412093470f1909fe016810920624194100827f215e0a141208611204e182c3ab84030512109421589fc8513000c98b89b8850b1bdc2509120835f144c016907300960b1c190811502b206bc21e91d10c8618ec29a82891222090c19182850fcd0a2609e80d3051208041204289827a11ba0d7c02d0a2641cc02582c70642492408a8159027a04740d7891104860b743088ae105bd06be289802d20e6012c1638321249204540ac813d01a60804306810c822b00b408a80e902b104561c784d707c200b407e81af267a0a2403789670df61bf47fd87d70f1a04543f5838113150a2616f841b0809) (ReplayFast.packedGroup 6 0x2524106821d05f6310c4b386890d0e028c07e85b90c5647ec0d986b7105a292210ec49f09e62a3c8f080c706f21adc403853311ea12b4432420d8fea1e34800849f09f2135c551867705f61a24343855b01262a920fcd35902dd078e0fc810d03c605bc9ac8431081a0a4a105cd1b228610fc3234207904e1b820f1c1e3230e2ee20f1c1e309f2200a0b4d317000504361038a93040e082c103810d02de4d6427c84d1041a3fc45408169043310ac8c0420d80122922105c00914924a4c55141c585e60712086c2070096002449d84d124b61bf4086420784fe0834103820b19e5081e1038292841b00248c38b2c84171f4c36d918c840f05bc9ac81f983c613e43db918483cb0c0492541e380960e3a0e2c4d1020a07120e9c1d3042a390a0e9c5791e6d071627c87930a2d070609490ac803313dc00c41b589362f5a0d7c25126d100661898018835b0b2c942413182620e1a0c5c4f9023310ac08c40f78fb61c243c680f70a2d05be025907c81e7057c07940f99ff61f5c07bc87b242d02a632881b50541027e08b815d01ed012e0bd80f9013e0cc4288867d0096056c00480a9112204e43da843d09220a3c93e88bd00e222d413680d5038a02742758744815302a40b780f9262a16944d3416f81521a6426b84f301f205e428c878d0dfa05248bb8a808237185c14f40f9813e144402580f9027210f424886f9031503e604f80f90096033408d816f010e02243d88229025e0e1c16e916282df033c0b7411b813e180428886a901f2033c02580cd098a02a408d800906120cc40c581ad215208dc16e82a3048106b6869930108d5062e07c80cf009605be06684c523e903e6054811b00120c2404f83310a2219f40258513112243b43e68699026e054435482b92152434c100846b045206cc1b393150a2610dc27984d7017a002428c80030f1a1bf4800816f0492152407c416f893e488208dcd9b013d041e1ab8b8081f3463451f40a982f6012c04f80f90152224207cc009020e0c2404f83310cfa012c0ad811b031603e43e687a924fa43540b786650cbe12640d691f70d164d720d6c09f009649f486a877706d2155c2fc8617018103e6004804b013e041c184811b031613a419885110cfa056c09b80f9232242a410388a91041062e636860d1b3d046e00481070612027c19885110cfa012c01c868502361f3406680cf098a047486890d30466168c14b817326be47d20b9d1f720a105be8c8826d1e4d0476274846908d611041b5884e8237056c09b813501f242a417490d3040213144268228820f027c083804a82170544088810b109d041e2ec834081e713a426683cf0ea9027e0bd804b01e6047c287813921e6041c04f83c309ae194427b851925c61e3437e92f6815302a421e850f02721244274886900e203541b08431229502a621e850f02721244196904910d201c406680a8813f05ec08380f3023e012c430811b023a143c09c90f3087a12440ad867b09d61e640b78aff070e21a4038809f031505be287813921e6056c21e849109d619ec3cc8597017a1c94336846908ca14f42a5811106e20a641e983ad013e0b7a08dc219023504768c380ab0aa206b45ff410782f6012c07984e90012047c2878139087a1244879810715fe0e1c434807106c2450c4c487550496159486983cf2551041e02580f3023e143c09c90f3087a1244274815b0e4a01844c4935d0f3221a4870802907ce0b7a079c10701e60474215842514f104760798107230e10ac12c817b170103ce079810709e6002408d8a49108e2a0208dc4d700122a14526811989ba1462083c04b020e046420d842d084a046c54785d9052e29da08dc40d14e504660bd84d709e614643c587d7020e2a9465b8a6b14b24b8c12a81370ca2096c51c916d1371042607383aa820f05ec02580f3083610b412c8b7d052e10342ec8ba881e713cc8c240a9898a450a04acef91f9e11e47da405b82222132025c0a901e6012c054805b04aa28ca02dd187049a2b92025c0a90096016c0bd8a6480b702a4025817b0129012e054804b0012041c09c84d704b2291454383810f2a1b740cc825b14a6016c4d9410781521a6454984f30512462a054c0a902f62e4c8c38a6a81531344054925b0dfa1e341c082591519016e333916c8097016c02580f382f6299404ad1871719016e404804b89a2012c02d925b0dfa1e340bd83811725016e004817b147a461c588404b89a20ccc177804b02f2496c08286fb0dfe1bf43eb872d0e7a1e340cc9369023e04e402d867909ee0c4c99585190ee619442be90d908721d742d7840901e60ca4157825d03a6025411685f70f561ebc0fc87830416196c30e827c81e7096412a8a2c80b705e492d86fd0f1a13441c0885a80970ccc268832d00b604dc02584f701e6047c083925b020a4a4c37d86fd0afe1f5c3c682bd265614640f28651083645b4157874b0eae45f41f085cb04d2050c25f82810f6e01341fe410789a2002412c8a43084a4b8c328825b22da26a2079c3130cf20bbc268800909364da41ae878b0f1a194437e916d055e496c0b3825d03a6083425b404b89a2002402586fd0f1a0e0412c8a9080b7134402d80a9020a15fc15b83ca8153002412c8a4880b71344004804b0dfa1cf43c6805b03321dea02dc0090a2a2932025d25b195a2932020ccb71fe6)) (q (ReplayFast.packedGroup 6 0x58c0bc804b01b20c4c020826f0bba0a0c26b8141045a1fbc28c87f508361034569414189ae012c0b180c102f22b045768329026e10941c092e30f1a194412d86fd055e273443782cd02810a0e0258163018205e41838abf15d6135c194842507024b8c3c6865104b61bf40db814110dd09be0b180c102f2211c57140d982c62b1426b83810f161f5c06c41bb82c606ea0e3c163018205e40e28af282c7058c0e38255081e2e4a12ec847170508e6053868304fa001c27984d5040e2f9a114c0a70d0609f400384f309aa081c5ed41c784aa03040bd81c6842f135c053886f0dfa1e341c08bfc838f029c5d541c5852e496a0b1c17b0181043e053930d1716135c10c886e820b13cc0538b9d261a041424d8162818303044ad80c10be6043a0c4c4d5040e2602087c0c1014e268a07bc25512e903060e280c109f2012c227810f067e06ec18e8b0309aa0bd43f880f70312400441887f50a32106c571839315a506ee0538b04821f012c22781c5018213e418c87cb03760314384870f0fbe043c33c82b519fe1a7c32a86530bda2fec26a92cd08e61cdc80086fd05f6310c3cb8c1f06f6085a087c7cb1ff61e2c3fa8319014e043c26a87ef0dbe106c0e3840d1779071e0dd80a717cd043e05384d7021e2ffa07bc4f901ed062617a867909f21e2c3c687d701f20624800869f0d3a09dc34386550ca616a43188734838b03040e281c70dea012a0e3c7391599071602580c10dea1f2c38787df04aa036605385768183030402580d9089d030606084d7259a07140dd84d7259a1f2c38486fd038e1c3c3ef84f906321a7c2f680c519fe15f433c9001021e012c227865308e61cdc60488f918861e5c60f8217814a156c39341c7814e463454a80052611071624d82628183144c0608123a6b20602060c04b089e030406cc33f01b22bca060c04b089e135c0dd81b52599029e06080a700120c0c00282890d1a05e2053c123018207140bc85110d521944300804b089e00140fd91490d1a135c279913b059a0bac0e38677045217744428b2d0fde1e2c3c687750dfa40040b3896708be203405380a50c56156c10b87c3166210ec27d81010c5a12041e3837c8453012c22784f3040e2c920e3c0c1038a05e46cd8b3c838b0304091873912c1048e060825d162d0466326816f045103fe27a849b0876071c1bf81230905036624d81c481830a4c06040c984fa047c27984d702322e1a060c0c10096036406440c184ba0644144804b04ba09f408f84f309ae032413783070d5e366c3db8c6d01821d3428c82390bd218ac3c5928301fe4114061825505062b8a14bc6fd07910a4e02580c909d60382147c14916850a2612e907c84fb0014025426d85e63fdc0b342658fde2faa064c0c904ca09740258005023e13cc136827d09aa081c3db8519045a0c3412d8b5d0ede281213ec26d0192099412e804b000a047c0d7827d17d61fbc116830d04b62d9c3b78a1484fb012c06481fb04ca0974002811f05ea135413e827f0f1a1bf4800935302ce1a2434380fd014616e431591fb20520dac166812f0c020f4213fc4f309aa1fbc3fa8519095e2ee213ec73913161fbc116830d04b625a43b7893284db099412e804b000a047c0d784f305ea13541378b9b040e2e1c5c984250fde1e343c786fd20021d649a9816704161a2434380fd01462df440985b90c560de48fd834f02110326064826504ba012c002811f09e613541368255040e2b8a136c0c904ca09740258005023e095457581af15e60bd426a826f084a1fbc3c6878f0dfa40043ac935302ce082c344868701fa028c0738ad90b7218ac24f884481930974566825d04ca012c0028b9304ba047c0d78b9b09e613541038b8704da25cc13787ef0f161e3482287750dfa082c5be8813019109b626a92cd0dbe12bc409426580960974002811f04de09941368255160600e45fd84d70ca20e043c5878d0f2a41143ba86fd0dba496c0a4819918122f945b9820b25062f1c061849f0991085e066812f098a193405a821684db099439c89a084cb09745d440c981922152078c1fb05fe40cc9a880f084c7113c025425d8d6e0c94957804a84a31db49018b4e849b031c3ad876c84933ac473d847f1d4d08ee7588ead08ee3a9a07fc0ff17d508e63a685db0c3e074433842378856156207fc49b01fd07e60fc8baa84671e343ca822d0dfa1b7492d819916d108b6179878d1b061e5210ec3770a3d070627b84d7038108364b985b5134103ce079875481d3138407441fd864e3c420fcc4710b89078e28187ba831708ec8ad416f816607f2086c3072545012e0f1804b09ae04340b7818b03f213e4103c42b057614620fcc009040e24ea0c5c0091296062c525416f83c607e4540410d82de0c0408684eb041a1acc81e86290c6e0c9425f85fd0b161a9a106c20d03c60872106c1f90096078c004893b1282081e4a182f30f660cf20fcc22d09f207e426b810d09d2078c004820d06c208cc3c686fd2002082c1038a4a84170d849a9886f01fa028c1058d1b0ade05ca119c4d70465083610681e314ed08ce28c838108361034547422d83f20834086804b03c6252c3f1893e841b043402581e3041a07e40038949043a1ed4131421d89ae2a343f88aa4841b1fd43c690010dfa1e2c3ba90451ff6135c08683d502de012c0f1800903f2) (ReplayFast.packedGroup 6 0x7a206cc00520e103266a383ba8183191c2eb9244817f001457e40b5800a420a058c6270bfe19aa053c0051539029694e80938b4614d2048c601065e06f441f92f3048219942d1845880b7475c004404b837a49da01fc005182d00ee00280908063001459c401b849e298200cc00511c900265d2800581820064004830303f6098c279803102b60cb48578d170ed214d4817824500de476c06685b90bb6135c002801b01462d6c98d82372301006e0fd8303082e0e0a002c03b003200c406080090ed207ec196815b060642bc68b8535048a476c2ed84d7000a012c13184f30036029c3f685190f161f5c65b8183007e2d3201dc01900620304004876903f60cb40ad8303215e345c29a824523b6176c26b85b904c613cc05388610a321e34800805b08be0bbc01d405b8032098c2798031018200243b481fb065a056c18190af1a2e14d412291db0bb6135c05388610a321e2c3eb80050096006c0c182071759012e1818959026e1d3c57892468063006400480c1003641f200cc0190182012c13184f300621a8c02d817b0126041413c87c302060622049c0191679016e01880c100960bfc3518019014e2d0405881048063012c131803109ae030400c805b165a096c21289d5264e4b8c2f4929d0b65016e00c8b168063135c060804b04c600640538b190e7225941968b2f084a0e043c5878d0f1e1bf480087592636147490480a30062029407e8b2708c217745a090230f2e0b34315805b1666474c8fd8b21069e127c1bc810880b7400460f87970ab619dc3ba8019014e223426b826309e60404226862d01d213ec2d5837d01fe1c8c24090db161d00ee0538be904321fa200cc09300b60064060804b04c60bfc279849f09ae02c405a80bf019209e481487db0f1a32dc28c841b081a01644bd8b550bba00ea064cbc704161bec07c817b134102fe060804b05fe02c413184f3017e09e40bd8188817f211c5f240b58032098c24d804b0182016c604827902f62642058c26309ae127c279804b000a03040539309179202c460e840d2052106c9a0409389ae024c02d82f30032012c1318005093e02d405f80c904fe1e343ca86fd249a1b7410587511025032602585dd04c6127c0608ba9178e1ce41b084311036040c05c810a817f098c27984d701920c4c4238be5045a230205ac0a7179230743f180b1814e08e460e40938032016c053804b04c6001424d92c726123024189822d04c9016e0b1809300b602c4025826300820304423873916ba06344b440b18182144c025844b0191024e00c826300960c1c02d80c1012602c427583b50bbe036431e85348163126c4238739036a06344c84093809603040c880b50191016e02d80930182012c05389a316ea2eac18682b7100206345f3409384c6006423880c1014e4c240258217016a02b45f3405b814e1ce45d54019803202c404980c1014e012c131800503f631ac3c587d700b602fc19081050252079a05fc26318d61e2c3eb805b196e135c3c686fd26a603f4800804b0182144c087924d0f2e02fc315846b051e0dac0c087ad0976110408c410f84c631ac3c587d700b632dc5b9405b84c631ac3c587d71ff6012c00280a700b604145bb8d3f03cd016e26b826318d61e3437e935301fa1e5436e900105e613cc02580c10a2604c43cb862b12aa043c3d6805b097611040c0811982320472087c0a7021e06645af4131814e2eb40cc8b76820b030422782ff068631aa049c09301820c9c058804b04c607ec17f817b09ae0bcc635878d0dfa40a443780a3206604140e088470bba260a082c0c12066029c2ee87e8812702c4082826318d6135c060809306260d74116913904b619442f4883f144d024e08280190162211c26b826318d61e3437e935301fa21bc05187950dba4004060804b03f604c427b867905e60c9c0bc82770f2e16e4064862b0c6247ec049836b041a1934938888882f302c45d441058162098c635878d009603040538bab183a239c81489a304b60b348e78a28816b0c1c2758f2b0d2a18dc29a80d88163030402584d704c631ac3c686fd02f1006606080a7020a135c00c81af09ee145c3c5878d0f2a1f5c37e86dd05e6098c437925b196e028c148804b04ee49342dc80b120662d1a00cc10509ae06bc27b85170f1a1bf492d82f30182012c05a81910626006489c822d057a17a494e8a16816b030402581fb09ae13dc28b878d064e0bfc0e0902902f6264a01dc15b064e07ec17f903305d202d405982670c9a00ec0124105835e13dc08280c100960c1c0fd85e509ae145c3c686fd04d906be13184d709e6145c3c686fd014e0cd2082c0c104fa135c082800709e6145c3c686fd035e012c0dd82ed0626006489c82bd0bd2071494e8232838b07141168a168377041426b827d000e13cc28b878d0dfa06ec0e341e782f6079a0e3c27d000e06bc0e2825c837709f400386fd035e030402582ff2052211c0e28bd8835f029c21381af0451041626b80c1020a13dc28b878d0dfa012c0bcc461014621ba082c4d70182012c13184f30a2e1e5436e8163020a06640dd8461055a011c12d90c307ee05e20ddc0a7038a2daa0bcc0a7038a28620b1c04b0d4603020a0c1fb064e1e9429a81fb064e1e9481781c9014214fc11040d98bb60ed40fd929d2489030613180c102f606ec0e380c109e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2a6067811d02fa05ec01d827d0152079c8b181fb020904be00281e6823b006407f8431023a0d940a68582823b160c2228142821704645df40cf8032169407f40cd819a38fc1098e5e819b084410a8f2480330064052c17d02f604da00cc1e5072a00640be80210d06029434b907b21c2143c09c817b0076047487982b8814b00640f280cf072a03348f989e1007a0292066c019081605f4010868303ca03340678395065a02140f985a3004a042c0978373014a1ef43b481fb037a40bc30082b882170b7413584da814b042c2008613014900660be81e502ee042c0678395065a056c0b9856b003219f434286a91152184c2d38d5d03fe189401481759b6603b40738e4c8033042c0ba866f00323ddc0768df482eb0794067810b02ee05cc1ca81c902ea078c2c780f483c715ac0f1859f01e9078e19685a70bfe40bc0bd81048393033c8344173872a41a40f1410b8c2e10cc010868303ca033c1ca8685040e0724287805902b600ec085820b02ae1de41f483e702e5082e02c815b07d605ec3bc81e6840f0e540ad80591bee039c01d8e51021605dc1f583f30ef20e3444741ed8d0600820f2c17d03c9079e00c87b883cb47ac0bd811f072a1a5c010813703ca1a1487686170201079634180190cde1b0c7e383790369013e027822283c70aec6f68deb073e3d8a0edc30503a31aec81c41c980323e0a0e3c35101fd06ee21985d90b2506be2ee84331e51048e28390270245065605683e282e30c5490a40ff835e2df417781bb179203fc0ca897b02e2095456c81c914ee44d42ee8bc709c22ee40e3881501461c247fd87310e7607b458e41c9835e09645be41c783762f244bd8167222620520ddc19503762ecc4bd80ff02e22df41f284130bd22f1c17d834b177106ee40880fe835f05fc07f419582fa03fa0c8c4b326c1007e283801e831b38a471184791c5905c61888bb305de48545dc41499e7a4d3a091c71d0aa63a22086c40b0485040e1e281e281e30dc431a836e81b31d0c2ba878708b60f341b840a59ee23da41cb8f7880970c9c02540a18142040c08680a504a602fa050c0d90d6e06640b881fb01b205ec18f82ff04ca48640e486bd0142009c19b853f03b6432c2f4910b22b2031c3ed9029038d02860e481fb063e0bfc0de80f101660282052c17b02060294103803b042e048c1168229064207ec13c812904161bec952814903cd02960528171817e06640bd826502470ad40da40a585fe07ec0868c7104d20cdc052410d82f6099401082790331040e35b80d981b205ec17f909f020600840cc826521561fdc957870904ee20ec61f4103864a4aba06cc6ad017d02d628790f30c9e2622023c6bb0af500fe05a803f114e0c44023863324b61bec7fd8e2117f5011e1478047016a229c604803f17d6238c901403f807e02d60bf828e807f0a3c01f804782fa14ba01fc8a706222cf4598862f0c5a13641788885051e096412a8a49156200fc40b8b0d167e32643fc856322b2307c2be8190807f229c59e828f02fa14bc46f8817167e4a7c12d82cc804300fc01080b50076040c18380470d7a043416b833a808f00fc01080b50076040c2ed83070506036423082ad03f6028c405812d008e4914861864b076a0c2c26787fb0011040e082803b020608cc131824502f608e418a86c7046d040e12b803b0432079c164820d045a05ec10b83150d8e070205ac03f0042048c054d359020a4d640c680d8804300fc01080a9016a0634053825926b2002205ad359000a1764276810301c205c401d80b504da07140d781bb04ba097c1798679032a1f3a081d359020502a601f8123004300fc054803b03021af418081e5004209fc37a85db0e9a07447bf86070b4a1b3213fc0bf049e029a054c03f02f6002400280a904fe200413b40a99b3602d201cc33103f600e430080a90481043e3eb86a0820b043c08242e7878a107c1ef42e3859a289a170c53d07b10b3650a863313a90b26104825902090b1e43a82bd868e013480141ff8b3e07fa15dcf651ed60e6c6f7417182e206ec18d81ae82e30c4c187817085731b0c08542afa5162342155c04322010a964178f6e85470b8c45c42a1888e191214cc0491c490a5e2e281f917450a4e244854309990a1e03780d284d340c417182d1064201bc8c7924880030b840008286837b0bfc9054005800a04de01d827c800b002401d8005030202d4049c327037a04dc8e7872b04d2024c8aa4291877a010c1b94005800a0b22147c005106d0a2600286d485070014152427f800a2dc213ec005251109de0028be084df0014251426d800a2d22133c00516dd0996002899a84c70014523425d800a2c52122c00514ad08e60028946846f00145454233800a29fa116c00513a508a600289c8843300144db4217800a24c2106c00513c5082e0028a22840f001451241e7800a280a0e3c00517ed07160028b908383001450641bb800a2b2a0dac00517e906be0028ba68333001460c4171800a2c02029c31d0a0a014c3ed8709199e05c43288690832316a42784189815a2e220c1c097251505e6189835e82c7202c61941318d6a3cc208ec6630c09046633f86810775043e00290e682170014324873e80b7001402d4109a0f61a4a082c00514d1040e002891482031b2c07280ed1b8503fe0028bc481f3001451040e98c26) (ReplayFast.packedGroup 6 0xf4c1f481230446029204ec02109c6005c1c2800501861bdc7f6807101ae0e3406990650a0e10f404e84cd05b60902061c0c30836005c0108091000a10cc06b901d102e02ac0d7825b00fa23dc0dfcdb51b6e08446dd41af83320d240d7892d13b62824503856300a61b420d7c2ef241202b426f86fb0e023fec82286ef0eca03bc0d7892f126e0f141738501042a10520d7d215037e284a0ccc9eb125627cc4eb89e905f605c2074c92501d227ac4eb89e9264605c2074c259069206741779215135d02ae0f69135124a029c17180ab04b20d240ce86c7135d02ae4f589d70f3627a2053c25b04ae033c03e827d14c5005e00280ab10ce02ac00292bd004210cc01080ab21aa005c2ee81af0c3215ac39740178156001401090bd00e2066486a801701ae07ec036860d035a155416a832f02b203a40538495255a162c15940e982b2024408f866f01d2099c089803926220ba214ac93702f224d2133c11f04b601f414b87711c2608647044199807a47ca055c0a30042024400280ab007a4d7c045880b086601ac0948817226a066412d82659726031c4b94147902e141c0a38cb28333066406389eb13ba284c5088179062e310a0ccc92b028b24dc49a92cf02f101ae033806900d63ab474a8e9d1cfa092c0cc406b80d6019c034820f1cf63a9c10884791d46047c0a281e6841f08641258e791d223a640ccc1df052a27720a1c009038e2b0c12d89c0815702ac07280e30042024400281290286202c0e5843325c206641c586f70a0e090c3068cb2833310cc7028211223a37ea0a1c12901ca038c1f88199028630ec9708c3d1c0a08446fd804902e615ac1b883ed0592047c0548b92833304a41f880e501c6096c40b814318764b8461e8e05042237ec02481730ad6016c1b88fe707da0b2c16481d1023e02a423b8a111426158c49741438866009c05e81fb1fce0b2c3078615035249ba094c14304b60372055c021015603b405f843310163c7407cc0f901fe08b48348ea081f33a9410a90691d5102fe75680ff045a3a8c88f8ea6815700846e58c25184602ac6e482190392371c6e280491ce60fb498882c926ad02ae219880b1e3a371410890691b8d029e09e9362812305fc010c17b0142029c0bd809100420bec13280ab1a5a02fc37d86b716b6083c0cc829b04cd02fe0bd82cd0122008434180bf06420cec16782651a5a1bec7fd80f9083a001c69f826681f31bec0bd832102520662048c2cd04ca02fc07c927901220662132c00504c90b3612782cd02f501060488040806300c408f42e985d203b4700820d1c110ba67cd8fb5042a384a100c30323e100fe01f852e8127024c10089f1226a063a171c9cf04b244d44d442018126096c12b81b5a26a29aa0bdc005030102c605e9298814b205c4d3409385c6096c453405b840207ec05b4041809645b40588cba8013237412a825b138900160be8005017e05ec12a8008800b05f4002403993ca195c5144031852e0964052400582f603e402d817b0126002401d817b0042001413380390061001634180050076002413381b5033200c418983f5008214043f0869d051e4a1c08f42e593be096c5a340f981f2096c12b8009059b028405341458a0e0512164c5070ef10b0e0c88056854b47642a282b284bf0d6c12f8f6d08fe3dea12fc4790549014612f8050857710d402342b99382107c4e142b5879e02da0f1c5fb03c50ab628384330c26079c1db814d1d150a8e7d782111f290a4646c9052851310d4177807b04b6096450789b9240609f489a8709140a289c80084e10f2e0e4c87c803e84bf097c2c08fe28507057c0ae87b08503010c078427f89661d5c870805684fb02b4063841f01de1bac3768ffb0dfa09e61618e2084ef3b3475d84791d8d09b672d8e6308f238e2135ce6108f638da134c243134d074e0e982691f3208447e64269843208347d141d39f7a3e340e48fb280ff138c03f40cd82d2074c10c80cc84c7141c06c912c84bf11e423b8f0284bb19647c340ff874e03fa03ec07d01fd094621480fe8497108c07f4245874a03fa11cc35301fd08de1d480fe8467127407f422d874203fa114c39f01fd08661ce80fe842b0e6c07f4211873203fa106c39701fd082e40a8250840f0b9415141db83b600ea0f6c88100750006169800083cf15ac14841e5823220820f1c1190b0d073e2b5874081b3138c283887f087a400c2cb846720c6002c06c41c9874603fa0ded0f3087a15720c5d05703e905de81e87fd0d1d05ce024931082b7188c08f915f000d01467e18fbd1de6125423d811f00a2001a0a1c143039e249a0a1c0c5018e270a09cc41901fd04de39988970806124c1e68338826b03946df412f950209645c3411d84b228c2085c0cf135e09644f440cf84ae096c53040b9887a1ba426640b589ce00ea054c37901fd0296552865714b1006605180a50b7200642858b5b004100660be80a902f602941fc85dd003203fc218811d232a1ef48a7812e815302941f783fb003203fc0ad850f0b3a17540858498814b028c00c80ff065a02a482480a502f605f409c8021007602d430085a5031640bc09a824b050102d634180b5051205e400440a98152006407f8431019e0ebc05c40cf8152006407f811d019d04be0f6812e826b0cb405b90d5221d047600b800b026a213a067c59d209d)) (q (ReplayFast.packedGroup 6 0x5c01084350032055403940198186005c0108033000a205c00c8031217a01c42ce80ae806300640108817002e10d4019800500e6020c01c80bd00ea013c08f805d006201967558eb508f239fa027c0210a0e43cc1564039802e008421a8073010600cc043804f0146001401c811f0a0e43cc24984451112002403c4039802e008421a8073010600cc043805b1fce0b5406780190d7611c4291852702ae0174028803901f644dc2d082a08073021c0418025013600e202ec6f7211e090a01cc28301063f9c16580512142030468b8535021900660108817002e10d401980050b3a064400f811f007200640398083010e033c0ab9229209e016c028825f1fce4b3c16a82cb061603ec012805d017a027489a81990156077c0728f5a80bb05bc8a181d1220e192200cc021002e10d42ce8033000a025c43392bd217a41e405b88230b42019402e801914e102ae0108033000a02f44b9913501c500e601c825b03f10176260852301c24dea00cc361078201c404b801901a90026072841b000a0174055803303064a2c073809900120b944c886cf062a02745c6841f1705039e74e81571cea11442298e9706ea3a7a055c00500e6219c0ba405d800a106c02e807310ce00ca02ec021000a039496780ab04b6017407188170185017612d841b226a042c05e805c81c72e1c5d58ba924ca2f8a055c005259e02ac00b40198032034a070c23d03c502fe0398e9b00ea07ec915832f01be02fc12d80e1018e0704509913502f22842070c0bf04b63a6c039807503f648ac19780df042e44d414a40bf9d3601d44b9807303f648ac197830b1d36037c0aa8edf018e05b40e28b97168a44d40908b95023e005c04182851886090c7a086fb0bd20a740874075924a031c0ce89eb04ae298a039c04f05be028c03980e5000a01e2039c0e1002e16749708021009e0b7c03980bf00e90386162860d0486030a05fc6f721d644846e3933d101611e489a8147000d01d609a8dd080e701cc237404f804201ec16f80e301da013c0488075102e001405e880b01ce44d4237830b04863a4c2f481e1033202744978937220a24b203ac0910185013e070807b05be038c07680bf09ca12e436085230c26030c027804907da016c02783630c1a167488f82431d6e11bc0f28073240201d2027c3c10dee013a073c0bd03f615ca070c07b058902be29180f5023e02bc12d8b4b022a25ca067c62b0066005c0108091000a020c85e8157077a11ac04981a1051a440c10d828b05aa48ac061c1b704b6094c56640ab80420a244f8407980f2096c5c98b4b049a25ca03cc9e5141e0934499404f8c1a090a019c0050042024400b8435006602ac40887d500f2013c492818f13d627cc4d5917f041502ae12b825b006600840488017086a01e4535804f8bba013c86b4079804200144d380d70bba0b7c0b790d704461ccc041815502ae1ec492886e701f500ce00280210122005c21a8079134e4b6489a80ab04b6094c5618033158902ae09480d70332095415c834d138101e60028021102e01e412d83491266027612d8a0505de096c056921513ba07645094079804200140488017102e10d44b98079033227ac4f482bb226a107c05680310cde399a03cc0210122005c40b843500ba2e2c0858b81102a44d43848b890dfa23dc621405d972600ce05680c7083e09f40f08e2b24be392200bc03301ca03ac02e840b002e001480e86f91c5a0554107406b9d4e11e473d403380ba1be402e840b0066005c0108091000a01ac03c901d072101e6002901d02aa055c00280790b4e15a42b3856d035611ac0ee840102d2249405389b280f316242c58243092a04a403ac249023d01ae02189e106b247cc0e5812900d5017601980170122008400282df00ba230c03a80791c0a08446fd856b0b4e162c7098477023e141c78492bd262101e674782de80eb039c07f822d1caa447c72d4063a0f60b7a02ec0ed01d636ec10c81c91b6e447c6da403380f200140108091002e01d402e84330c1e185430b809d0156037c061807d01ae497c06c8e071bfa379c70c8e1700c60f7401980cf11b240ba06cce030422382a061c6f71cee090c6e68dc51b8208c40a140ab813a06fc37b8e77048604a46d8409d81ce038c04e80ff015639dc713409d81ce4cbc72b8e77013902ae07380ff045a394a04ec2151cb901e6002901d012202742058078813b00840028091002e01d402e8615004244d40ab822303620c0c11282dd054901d62198075014a249405380e909ce1aec055857080eb01d42198f2c80f3048c4d3405d813a005c02e807900fb030c07181ae80f3102c02e809d0042138c00b8091000a07b406c80a5102e03840948079211210f408f81af02aa01f40c6819904aa02b44e041afa65e030c11680e71c5101e60a8815700f203e406140d983da017401084e3012203640d7811f08ce054402b41ed886600820d7c091087a047c010843301b3017404e841b0042024400280ab01b204a4091c60f0485036600b8021012200140d7807d80fa030c12d8155031a036405480ad1701036674881df1d31030e99781bf01be371c1088dc480bb017421e935680bb00840488017013a01744d384e308ce11947ea80758c2a088a02ec6f709c60e141f886970486005403a8507087a0d1c2a9805d235203647ea87990c3e) (ReplayFast.packedGroup 6 0x68c09f802102fa141c02580c302ae0ec424a866919660a04022803f1fca3f141088faa809700ec09f804d00e6012c0574073a0ae052c831404d807605f400d813f0016315c956859b100a149402c80d704c24c44057905705624ddc1d988390f320acc0cf9087053d011625f9090807704fc01d80910042141c00f82c30a56438427280868077011401d404b85564c42022c13f00f21254309860d0cd2006c0d1843d225a12c425e846508d201342b581cf077601ac3a48153016d00ee09f8079092a0284309860d00b2006c0d180d500e607fc025802102fa141c02b85270986035c2db82cf0076027c155804500f901ce09f8079092a19a400d85a70ad6074c06c817f0d7a01cc14740d9827e125433485a70042024c27e803881ab04fc0508158819f08dc10c81c91bf102ee35d8020814304fc03c801b0346028404280810042015c222802501631834309815303fd0286010813f00f2006c9b180c302fe079c04981d280f304fc1d8813f20ae01e41584095a01a0dc404a845c80f3121c03c866920c641ec245905701620b7c0c080a1267902c6293860d00f2016400d8613048602c405d800b262205fc2d189a709fa024c05292e1019308dc0e48dfe8177002c98885270036068c09f85a7048e056405d92ac816304fc2348347039e15ac9bb8029026d006e09f801b0042032443f80b10cc21aec58540c98036008435d813f25be032475e81d48193008409f81590192075200dc021027e141c06780d509c604ac879912d0cc219a482b9063002a056408983b30036191c29d937700b21e6421983d281ab033c09f815901aa032430a82c28193415c834858d05624ab433080c90fe5035628380d520ae41a415892ad207e1fca06ac569092a124433087f3096605da067c507027e09fc29583b1092a4d8c33080cf0fca18540bb40cf827e0ec424a93630fe50326182801a8187055c8a3828d05964df498c40b18a0e04fc089912d0762315a01dc17d0cd21984130813f0162491c16c82db0b4a00ec061811304c5030e00d92c5029202ec3f993288177069c0cf83bb02ae14a4309851b017a118a058c5a50de6098465481c3004a057c3308059054e08140ff401b8d76006a009c0130047205c0104013812205ac01080d700ca106c00980bb023e13fc05880c7015232447548023078a1c7c20a84750ed6137c39b4023804602440108433170d008e0488013023e019405880a9018e13fc010850908661ad420d92030e1a1c2c36c86d7027210542f484ad078a1a940118651090a048412a8ab88163008421980910026047c4218ac517024784384824f0dfa298c5f191351729004e048816b0042035c21980650836004c4218ac501ba2e0405684df049e298c89a8b9517c61bec3808ffb0dde1d948f480ef095601ec1ef834f01fe03e4405932e8027008421980130162030612a8ae28163004c90187090dfa482200dc4e70d71004e0108131012210cc060801315862ad4567831506aa1b1c5534013812200842198013171244d400d4013a03e1c3436c87090ec6031c28180910042142421986b500ca106c1e28103002610542f486630d560b2c06184e70161030e1e2818909be09f410a83de81830084098809108660bec0608ac302e22ad2060c021012210cc18c9215170d02c62e38406815702c47d380ab1c3d006e08e801a817f13946ed40b5816a0a8c0e482191f1102d67e48f9f041a3ee2052c0a51f3102be05780b181b208b407f8f90815f387c38880ab842a3efa053c0a71f2637ec1168f84814f029c07f82151f59029e70282111c19029670880ff1f9902763a0845d0a72025400a9062812b14ec1b483d2810f021c25984e300f20602043cf330107020c7d38fd1048a387a041c0831f3a08dc7014083839203fc70a407990d22bfa03ac1f3051900ee259813f0962124482b803b09c612cc09f84b1092602d429284e500ea1fcc293859b04c24c6416582b319ee02c203ac03b027e09fa039c26102f6169c17e931280e31e5c60f8d2d0d8901ae29f80c880cb10d4010405d88b628ba01cc04f007200144928105014a019412b89f5063a34b402e86fa80cb013c535405d9ff638844f540398072013e12c825b137100e601c8005124a041405289a70012017412b89ed13ea27cc18e82350d76273c02789ea80bb00e40028925020a02944d3800914de29b4532831d046a1aec51e8a63009f1b1c0dd810a807300144928105014a269c004803904ae29bc536867b14c6205438486fd24b628f4130830503b607dc09d84a5014e02f406991ef086a0b7a01cc005124a041405289ab13ea0d144f5403380d63ab200cc01901ca00c604a870708f611dc777401980ca006423d847f1d5100666158e788013001400480d70042205c0048019004219bc2838031000a00e2018c66f00da01c42c580f48013008400b84350186005c039808701060a0c01980190042016c40b8fe70cde172416a85070062090c2c885fb0012139402782b503c9002600c801700e6020c01088170cde00c412182bb010e00cc02d8fe70616028c0028009033202740a2404f810e020c0dc403199de0a12004c033004201cc945809b0032205c00b866f0a0e17240678083050600142c885950bf64a040f284e3001202fc0ef8f58803300c400c800500da00e685e80328063))) (q (q (ReplayFast.packedGroup 6 0x340059063055214e41b6845b021101f62ba875f06e200340058879055201f204cc59722120234831800b01e1023604e900c8113001c04a815a8107020c7e88e1f04523efa042c15d088200a2041c083046e08b47db40839c16086470a407981c2021c7e040639cc6395c1068e5c80bb396c1088e5480af097402b847708f23baa02bc8bb1dc9013605a83d705820f6c02b8e528077021c016810500ea00f43e2805d0c1a184c01d815b009a018c0028a9f048601e47d680e51d5101760168075007a1f14082808701aa03bc06d80e30c122a7c02e804d0486018c7df8079839200bc7534075810e10041ff8613097a0352031c20d0152021c016815502ae01cc01882770b160b8433587470b4e189423281d300ea115413a8b28809b00b402e804d00c6184c200800502aa2a7c02b8f9301ca3a92031c1551f4e015e10c84791dcd013602b804c80bb188c07785d9000d015e0168f910c2605340ab811c809b3e14043802d009a035425e80db021e2a7c0728ea0809b00ec7c28f870c4608cc1258bea8077000c016c0a7019e029c0168dfd041a381a01bc091023d00b60538229048a3e1a012c3bb0a6a00b200bc85d1de1004615880088007000c0088015002d00461db8155009a00443d88057098e130c259849501c6162c1df803b01a900460aa8003000a02440718015002203a40b180570966038c24a801101aa162c07a85a7002606ac4924011892a162c07180ca8007000c0448015010202140aa80e3020a07b4008802506e614e483180f4804b04d4001808902aa038c0a6813b0921000e00180c901120054040808502aa038c2d1859f0c2a183c831804d01ea00940a985ac806b050c4b9400382ae022404280f1026e000c00a8091008e2e1c00f8b5d17ae2f9413d8b2480230244029400381120f54115808503ae04d412881f303e2000c0c280350472071c01b82091906088c371812d2516060c04c812b0e261c64046823f022e419c02e8e9b1d7e05540088ede80bb01747568f551d9a09c41178aae80bb11c41374037811204d40eb808507aa08ac12881f3006a071c0018471017a0b040b486e30e32419c137403587aa3d9401a80ad1ca900d67ca800304260614096928b030604ac0468ea3022e3b0c01b819702aa1c4c0088ee6803f01742c68053003e00d4988401f80f201742c6801f0b4e005409a8063115a4b6c0fd8f2e80c701e402e858d003e169c415813501c6062c0d28063017a02dc0a6814680c701742c6806300f31be402e401f803e055c8d8401f80ba005403c85c9002a168c37b85690ada4ca48e291b10b46054400f860d09fa09044d340798ad60374041405d81f246c407c8053026a038c023805d01ba035408584b5091e1fcc3ee81a11141017602380f900f21bcc029813501c60174088858b08421fcc33680f50b4e110c0aa813d239a34d407d8025014e051c128812e8223011c07c807900a604d4071848f0dd2042c221860d0c8a06842db810183fe002202ec0470de604d4071859d01ea04640aa813d078203ec24786e9098e042c221805d0c1a0eec0d085b681f7038c24487f3051a3ea40a3907481f301e40718151024612542c580cb81ba03d203cc053027e011409140538206011c06e80fb00a603e403c80ff0252162c09f928080f3038c2c683af002a4a040de4053808e03ec2b581030c1a0374002843d01c6055c0a88113022243cc09485971ce60ebc415801520f601e416f81010052032c02981391679014e029802f0abe326a065cbfd0196092c64a40fb81c604dc07d815102261a2c8794149951a09645c94147810e057c8104145832a1d843b38ffb0e0a09e20a1cb8704fa2e4a09dc0e321c21f1a06fcb5b183e037c41e4135826a055430986f9024504e65b982b7175104de21e811c826b038c30980e9000a4a6443382c4826304fc330801e814b4af416f401b814a006c70d82451f4504ae05e80991fe901f6071845a80e701cc095821900f904ae7b282111ed501ce7b68f73041a3d9a010c073004101360268020808b011401040938126008205fc0bf004104a69b1802082470b0c0104121836a0082028c0510041015e02b802080ff01fc010411da112008208ac2630041043e8208020821b1c54010410b83220082078c0f10041011e023802082130b1c010401f803e0082029c053004104164088020820704ac01040ff8e3a008207dc347004100ae015802081f3400c01040ef9e520082074ccb30041039e89a802081c7141c01040e189c6008206ec6b50041036e285802081b31b0401040d58a560082064c5290041030e2938020815f149401040a18a46008204fc521004102562738020810f1394010407d83923d8a03cc58d021101de06d81eb103101ce2738858809b111402b404b93aa289c9498a14808b141c00a813f0b4216940c986130c1a011424a917d0562124c03b844308b2178a022c60d0c26005409f81930b4a168435d817d0cc21fcc1dd8153008a015c26184450b6e351c3d882dd05ae0b3c10181590e2e4ab40e640458c2618340a9806507120ebc37c80d30a4e146c15782de80771684309860d02a6079200dc0c90149005601080150a5200ea00ac045004200ec00d813f10fe4d8c1a3866920ae418c9bb801500960f9c02c82c880970d1c80182bd0a0e016404a40458036) (ReplayFast.packedGroup 6 0x2e6c0388b92801b0244002897300021bec7fd82651ac9002e0018091000200144b98065004204841328b9305ee359490a8709170e1bf40b08cad1735002600480e7001a013a004c00b001200362d280028017000c2d2825b000a24cc12d8a290006000412d8065144e0bc4188825b04aa13842b180df081a1fe432a8653140a456441285bb242a16f2004c0050122096c4998a2904b6289c004804f04b6095406f85b900960cac4e54001800200da001c00300021854044800303da003c712800d000a002c0698f2d0c2a3c741118ce100024d5c0488ff1002202a40a440118a9e38a2007c00501220044001860f0c2a07b401a80150026003c00b92bd070a00e40d485be802f000c0f680010c2a183c9ab8011000a024401a80150026003c01182430522163c7f885a7037e15b42b482e102aa055c028846b051a024a00ac2550029004e2d180050006183c30a81ed0026005c7f8822311b207bc8174017800607b400086150c1e4d5c00880050b46004c00b80230b3e0464057809f0c2e06fc0aa8157010207c4613804120ca3ffc33784cd004a0b54165843f0c42029c81e803f00a1005e14882431fe207c40df4013817a202c85e8012802b256c571827d15d5004e00f81fb035a314a008c00100064d5c30b807b0155003e62a80bd03f606a40d681e8800f02444588972800702440018007001e00440098f3d1e5a00140f78015002e02fc44b80e90c1a006461f902f08c500660d982df203646ba009c0150026003c00381f50032033411180ad000a2a0404380b48033005400bc6130105005600980110002047c67081e7020a05540ab801b01d600c2009c011001e001c00a81f3092e004a00ac015002e396c1168db8802f08dc10c8db6802b398c72e82291b75004e008800f0002047c00381f519c2079c082815502ae09b400d8013057e3972009c21904d500460078001000e4d5c01681f30022018c02e82190392394a008c02d000e01d4000811f01d63fc4111861302aa1e12007c00126ae00440168157000a003c2c78012801f00440168155000e01d4039800f0002047c00a82b100ae07241068251002e2d7200ac00f000e004403a824b005a0554000811f0b16169c2b3804d179d00460078011002a3cb4670911d0b1e01da008c0190086022c0348067030e004200cc005000e447c88e858b0b1e020c30980bf05be406c008401584a22812007c015223e00540028001023e001c007911d0b16163c2c4803102aa020c30980bf203608ec121802e801f00140008e25223a003400582ab0b16163c2c4800f03fa0344017823a802b0014000811f26ae00b40aa81570062162c009c5a70ad202748d8846b007e074a003c013007a000c00a93110076004c01e801500060004405808b030607cc0928091017a039c003928b013604b423690c102aa055c00c801d04961e1200ec03d262201cc2d1859f03e6039c3e280270c1222b4641823f0039009e01e931100e6039c3e2824300d6080400ec64903a6229c13988288033168c2cf80e7000e184c061860d0142351c0f28018802b004c01e801510164a2c670808b02ae0474085843f016100560098001020a00540ab801a802b004c0aa80910002000c0098005153e006408f4013802a0004001802d00f2049c0ad8013020a012498880050ad60fb400e802702b2006c11d802f0052151433f85a700aa00cc30680828067186424680a1010a053a014c535004a163c12140278ad6054401980310cde162c2d3866b0c4e32ec017401d820a00142b58001012e489c85e806d006219bc03793770766050406b401b8192066a00ac003005a004c0249311000a006c06c860d00b200740598675002a035c143805b09964a6c16c80a1005210fc08040158006005200fc243035a016c2c7822103de169a00ec0030026006c306805901b200b40938049262215ac99e9227016e00740a9801f077610fc05080f2803f163c2cf82688037000c0414015a5c203b407282191b8d004e14c802c80074d5c000c0450002021c0f68005026a006c071800301d203640298173020a376c39980a5002a038c1b981330b92124a000c04500360004799804500b2037400d801501c60384013808d025203fc2e4885f0525000600f80131fe20002009c0e1087a006c0228f2d002a038c1038013021a04240a88539092243cc03090630132202c168821e8027038c21e80e1040e040c7968f010aea01fc3c4800d043e0b44169842f00fa02e414981148003007c0488103000a02f4307804700be00040118013127100060228015044e10f4022801b1e0201fc005800d01c63c24154800118ee116a02fc01b008a3c0400a80e300be023c1138f0918ee01f2047c01b011e43443df4047887a006c02281cf0219007e0228f330037000c00d80450c2e02ac00d81ed20d6202c73b811a8037031c022804700060244002801f0c9200fc00d40c7826e044c070843d08ca011400a80e3037a1a2c30f858b011e19b205dcb9512ea09f45c4407185f6031c26c8677063a205488592150e1217bc2f586fd20020dec343862d00e1011604885a500120194001859d026a024402980450262168405d84b5004a001406b82c4819310fc30f810c8177038c06a40b59bb60a1c16f40a785160a341818ce6813b025405d87e4811b21e4071808d01e2)) (q (ReplayFast.packedGroup 3 0xc04880650012008c0158007000203dc4ae4001800e000c0328009005604140008be505de003a000c00109fe001c001800901ba01940158023020a02445678b89018a002c8f440078012008c0828091000e004447b8acd18860c64006401185e2001c0048023020a0304007c3110012008c00080ad0d36485437d8ffb23c22baa003c00900460014003400b8e121c3437e87630db2137c00080ad09fe0014001809100ca002c5ca80bb083e0f14173807b043a1052005c95505d6024404a80e7207a041c2dc8144801300240028003012201944b98bab063a002c5d482fb09c200340b28be302ce03f45c380a324c2) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29202 : (runProg 6 (evenMask 217) (s29202,get4 s29202 0) p29202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h60 h64 h76 h78 h80 h92 h103 h108 h116 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4244 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z5384,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,Z5838,Z1973,Z1973⟩,⟨(R u120 Z2822 120),Z6846,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4440 u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1342,(R (R Z5478 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2210,Z6114,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7082,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z466 14),Z4671,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1530 93),Z5580,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2396 45),(R Z6399 u64 64),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3455,Z7390,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5282 u60 60) u124 124),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1787,(R Z5717 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2588 49),Z6624,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3735,(R (R Z7731 u64 64) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4294,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u88 88),(R (R Z5409 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z5956,Z2035,Z2035⟩,⟨(R u113 Z2927 113),Z6876,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z244,Z4519,Z244,Z244⟩,⟨Z1382,Z5502,Z1382,Z1382⟩,⟨Z2253,(R Z6166 u64 64),Z2253,Z2253⟩,⟨Z3237,Z7128,Z3237,Z3237⟩⟩,⟨⟨Z531,(R (R Z4728 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1581 93),Z5616,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2470 80),Z6444,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3503,Z7531,Z3503,Z3503⟩⟩,⟨⟨Z921,(R (R Z5310 u60 60) u124 124),Z921,Z921⟩,⟨Z1827,(R (R Z5740 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2666 116) 120),Z6684,(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,⟨Z3810,(R Z7750 u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z5434,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6004 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6951,Z2991,Z2991⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4579 u60 60) u124 124),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5530,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3310 120),Z7248,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z550,Z5213,Z550,Z550⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R Z7580 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z969,Z5331,Z969,Z969⟩,⟨(R Z1866 u108 108),(R (R Z5771 u60 60) u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2757 u56 56),Z6735,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3857,Z7789,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4384,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z5455,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,Z6064,Z2180,Z2180⟩,⟨Z3041,Z7007,Z3041,Z3041⟩⟩,⟨⟨(R u8 Z357 8),(R Z4627 u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1495 93),Z5554,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6350,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3351,(R (R Z7346 u92 92) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5244 u60 60) u124 124),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1749,(R Z5682 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z6574 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3671,Z7625,Z3671,Z3671⟩⟩,⟨⟨(R u24 Z995 24),Z5357,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1947,(R (R Z5808 u60 60) u124 124),Z1947,Z1947⟩,⟨Z2778,(R Z6807 u92 92),Z2778,Z2778⟩,⟨Z3886,(R (R Z7829 u64 64) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5389,Z1095,Z1095⟩,⟨Z1980,(R (R Z5850 u60 60) u124 124),Z1980,Z1980⟩,⟨(R u120 (R u116 Z2867 116) 120),Z6854,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4459 u60 60) u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1355 u92 92),(R Z5482 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2231,(R Z6128 u92 92),Z2231,Z2231⟩,⟨(R Z3182 u64 64),Z7087,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4687,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1552 u78 78),Z5592,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2411 109),Z6410,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3462,Z7493,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1800,Z5723,Z1800,Z1800⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6634 u108 108),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3756,Z7736,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4304 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),(R (R Z5416 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2043 8),Z5976,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2942,Z6892,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z260 8),Z4534,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1406,Z5511,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3260,(R Z7138 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z535 u12 12),Z5196,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1591 93),(R Z5625 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2481 80),(R Z6498 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3525,(R Z7538 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z926,Z5314,Z926,Z926⟩,⟨Z1836,(R (R Z5750 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z6696,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3817,Z7761,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4339 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R (R Z5440 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨(R Z2995 u124 124),Z6963,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4591 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5536,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z6240,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7258 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z556,(R (R Z5219 u60 60) u124 124),Z556,Z556⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6544 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,Z7589,Z3633,Z3633⟩⟩,⟨⟨Z980,Z5335,Z980,Z980⟩,⟨(R u45 Z1886 45),(R (R Z5787 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2763 120),Z6740,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3873,(R Z7798 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4392 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),(R Z6074 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3045,(R Z7015 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u8 Z366 8),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1499 93),(R Z5561 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6364,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R Z7355 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5255 u60 60) u124 124),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1755,Z5691,Z1755,Z1755⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6588,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3680,(R (R Z7696 u64 64) u92 92),Z3680,Z3680⟩⟩,⟨⟨Z1003,Z5364,Z1003,Z1003⟩,⟨Z1953,Z5816,Z1953,Z1953⟩,⟨Z2787,Z6815,Z2787,Z2787⟩,⟨Z4192,Z7846,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1107 24),(R Z5395 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1993,Z5856,Z1993,Z1993⟩,⟨(R u120 Z2874 120),Z6860,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4474,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1359 u92 92),(R Z5487 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2237 u108 108),Z6135,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3206,Z7098,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z500 76),Z4702,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1556 29),(R Z5600 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6420,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3467,(R Z7514 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3762,(R Z7740 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1155 24),Z5422,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u120 Z2068 120),(R Z5988 u92 92),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2964,Z6909,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4544 u60 60) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1410 u92 92),(R (R Z5518 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2313 109),Z6196,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3293,Z7150,Z3293,Z3293⟩⟩,⟨⟨(R u76 Z541 76),Z5203,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1595 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3581,Z7543,Z3581,Z3581⟩⟩,⟨⟨Z933,(R Z5319 u103 103),Z933,Z933⟩,⟨Z1848,Z5755,Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3823,Z7772,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4357 u60 60) u124 124),Z88,Z88⟩,⟨(R u24 Z1206 24),(R Z5446 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨Z2999,(R (R Z6991 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z347 u72 72),Z4604,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1487 93),Z5542,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R Z6252 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R Z7271 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5224,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1723,(R Z5664 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R Z7598 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z985,Z5346,Z985,Z985⟩,⟨(R u109 Z1917 109),(R Z5794 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z6771,Z2770,Z2770⟩,⟨Z3877,(R (R Z7802 u64 64) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4404,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R Z3049 u124 124),Z7029,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z406,(R Z4648 u103 103),Z406,Z406⟩,⟨(R u29 Z1504 29),Z5567,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R Z6376 u108 108),Z2382,Z2382⟩,⟨Z3413,(R Z7363 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5262,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1761,Z5701,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z6599 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3708,(R (R Z7704 u64 64) u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u116 Z1025 116),(R (R Z5370 u60 60) u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1962,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1962,Z1962⟩,⟨Z2805,(R (R Z6832 u92 92) u108 108),Z2805,Z2805⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4282 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,Z5402,Z1127,Z1127⟩,⟨Z2002,(R (R Z5867 u60 60) u124 124),Z2002,Z2002⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6865 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4502 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,(R (R Z5496 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨Z3211,(R Z7119 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z512,(R (R Z4723 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1567 29),Z5607,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6432,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3493,Z7522,Z3493,Z3493⟩⟩,⟨⟨Z906,Z5302,Z906,Z906⟩,⟨Z1820,Z5732,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3767,Z7745,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R (R Z5428 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨Z2979,Z6924,Z2979,Z2979⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4556,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1415,Z5523,Z1415,Z1415⟩,⟨(R u109 Z2317 109),(R Z6208 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,(R Z7169 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u76 Z545 76),Z5208,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u80 Z1648 80),(R (R Z5644 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2506 113),(R Z6524 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R Z7550 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z959,(R (R Z5324 u60 60) u124 124),Z959,Z959⟩,⟨(R u116 Z1856 116),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2734,Z6723,Z2734,Z2734⟩,⟨Z3847,(R Z7777 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4364,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5451 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2159,Z6048,Z2159,Z2159⟩,⟨Z3019,(R Z7000 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4619,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6274,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,(R Z7313 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5230,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1734,Z5674,Z1734,Z1734⟩,⟨Z2522,(R Z6567 u64 64),Z2522,Z2522⟩,⟨Z3656,Z7609,Z3656,Z3656⟩⟩,⟨⟨(R u24 Z990 24),Z5353,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z6796,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3881,(R Z7814 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4412 u60 60) u124 124),Z139,Z139⟩,⟨Z1329,(R Z5473 u103 103),Z1329,Z1329⟩,⟨Z2198,(R Z6100 u64 64),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7059,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4661 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6388,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3430,Z7375,Z3430,Z3430⟩⟩,⟨⟨Z776,Z5271,Z776,Z776⟩,⟨Z1770,Z5708,Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z6610,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3726,(R (R Z7711 u64 64) u92 92),Z3726,Z3726⟩⟩,⟨⟨Z1065,Z5375,Z1065,Z1065⟩,⟨Z1969,(R Z5831 u103 103),Z1969,Z1969⟩,⟨(R u120 Z2815 120),Z6839,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4224 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4247,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),Z5385,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,(R (R Z5840 u60 60) u124 124),Z1974,Z1974⟩,⟨Z2828,(R Z6847 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z176 76),Z4452,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1350,Z5479,Z1350,Z1350⟩,⟨Z2211,Z6118,Z2211,Z2211⟩,⟨Z3158,(R Z7084 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4682 u60 60) u124 124),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1531 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R Z6400 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3456,Z7395,Z3456,Z3456⟩⟩,⟨⟨Z830,Z5283,Z830,Z830⟩,⟨Z1788,Z5718,Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z6626 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3738,(R (R Z7732 u64 64) u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),Z5410,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u8 Z2037 8),Z5958,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2928 113),Z6885,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,Z4520,Z247,Z247⟩,⟨Z1401,(R (R Z5506 u60 60) u124 124),Z1401,Z1401⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6168 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3242,Z7129,Z3242,Z3242⟩⟩,⟨⟨Z532,Z4732,Z532,Z532⟩,⟨(R u93 Z1582 93),Z5619,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2471 80),(R Z6448 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3505,(R Z7532 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z922,(R (R Z5311 u60 60) u124 124),Z922,Z922⟩,⟨Z1829,Z5742,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z6687 u64 64),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,⟨Z3811,(R Z7751 u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4335,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5435 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z6952 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z300,(R (R Z4580 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1468 29),Z5533,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3313 u124 124),Z7249,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z551,(R Z5214 u103 103),Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6538,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R (R Z7581 u92 92) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z970,(R Z5332 u103 103),Z970,Z970⟩,⟨Z1871,Z5773,Z1871,Z1871⟩,⟨(R Z2758 u56 56),(R Z6737 u92 92),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3861,Z7794,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4387,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R Z5456 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z6066,Z2182,Z2182⟩,⟨Z3042,(R Z7009 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4628 u103 103),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1496 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6352,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R Z7351 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5245,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1750,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z6576 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3672,(R Z7688 u92 92),Z3672,Z3672⟩⟩,⟨⟨Z997,Z5358,Z997,Z997⟩,⟨Z1948,Z5810,Z1948,Z1948⟩,⟨Z2779,Z6808,Z2779,Z2779⟩,⟨Z3922,(R Z7830 u108 108),Z3922,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),(R Z5391 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1983,(R (R Z5851 u60 60) u124 124),Z1983,Z1983⟩,⟨(R u120 Z2868 120),(R Z6855 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z190 u72 72),Z4463,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1356 u92 92),(R Z5483 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,⟨Z3183,(R Z7088 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4698 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6412,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,(R Z7494 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),Z5724,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6636 u108 108),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3758,Z7737,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5418,Z1148,Z1148⟩,⟨(R u8 Z2045 8),Z5978,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2946,Z6893,Z2946,Z2946⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4536,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R Z1407 u92 92),Z5512,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2303 45),Z6184,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3261,Z7143,Z3261,Z3261⟩⟩,⟨⟨(R Z536 u12 12),Z5197,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),(R Z5626 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u108 108),(R Z6500 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3564,(R Z7539 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z927,Z5316,Z927,Z927⟩,⟨Z1840,(R (R Z5751 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2687 49),(R Z6700 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3820,(R Z7767 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4340 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1202 24),Z5441,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2145,Z6024,Z2145,Z2145⟩,⟨(R Z2996 u124 124),Z6966,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z320,(R Z4592 u103 103),Z320,Z320⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6242,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R Z7264 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z557,Z5220,Z557,Z557⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5660 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6550,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R Z7590 u108 108),Z3639,Z3639⟩⟩,⟨⟨Z981,(R (R Z5337 u60 60) u124 124),Z981,Z981⟩,⟨Z1894,Z5788,Z1894,Z1894⟩,⟨(R u120 Z2764 120),(R Z6741 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3874,(R Z7799 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4395,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2186 u108 108),(R Z6076 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3046 u124 124),(R Z7017 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4643 u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1500,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z6368,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,Z7360,Z3392,Z3392⟩⟩,⟨⟨Z724,Z5256,Z724,Z724⟩,⟨Z1756,Z5692,Z1756,Z1756⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6592,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3682,(R Z7697 u92 92),Z3682,Z3682⟩⟩,⟨⟨(R u24 Z1006 24),(R Z5365 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1954,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1954,Z1954⟩,⟨Z2801,(R Z6829 u92 92),Z2801,Z2801⟩,⟨Z4194,(R Z7848 u64 64),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1108 24),(R Z5396 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1996,(R (R Z5860 u60 60) u124 124),Z1996,Z1996⟩,⟨(R u120 (R u116 Z2877 116) 120),Z6861,(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4476,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,(R (R Z5491 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3207,Z7099,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z501 76),Z4704,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1557 29),Z5602,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R Z6422 u108 108),Z2435,Z2435⟩,⟨Z3488,(R (R Z7515 u92 92) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5296,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3763,(R Z7741 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1158 24),Z5424,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 Z2070 120),Z5990,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2965,Z6912,Z2965,Z2965⟩⟩,⟨⟨Z283,Z4547,Z283,Z283⟩,⟨(R Z1411 u92 92),Z5520,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3294,(R Z7151 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5205 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3582,Z7544,Z3582,Z3582⟩⟩,⟨⟨Z934,Z5320,Z934,Z934⟩,⟨(R u116 Z1850 116),(R (R Z5758 u60 60) u124 124),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2713 113),(R Z6720 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3824,Z7773,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4358 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5447,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,⟨Z3011,Z6992,Z3011,Z3011⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4611 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1488 93),(R Z5543 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6256,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,Z7285,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z593 76),Z5225,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1725,Z5666,Z1725,Z1725⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R Z7604 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z986,Z5347,Z986,Z986⟩,⟨(R Z1920 u103 103),(R Z5795 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2771 120),(R Z6772 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3878,Z7808,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4409 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,(R Z5465 u103 103),Z1322,Z1322⟩,⟨Z2192,Z6092,Z2192,Z2192⟩,⟨(R Z3050 u124 124),Z7039,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4650,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5569 u60 60) u124 124),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2383 45),Z6382,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5265 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1762,(R (R Z5705 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3715,(R (R Z7705 u92 92) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u116 Z1031 116),Z5371,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1963,(R Z5827 u103 103),Z1963,Z1963⟩,⟨Z2807,(R Z6836 u92 92),Z2807,Z2807⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4284 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1138,Z5403,Z1138,Z1138⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨Z2893,(R Z6866 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4503 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,Z5498,Z1376,Z1376⟩,⟨Z2243,Z6154,Z2243,Z2243⟩,⟨(R Z3232 u64 64),(R Z7120 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z524,(R (R Z4724 u60 60) u124 124),Z524,Z524⟩,⟨(R u29 Z1568 29),Z5611,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6434,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3495,Z7523,Z3495,Z3495⟩⟩,⟨⟨Z907,(R (R Z5304 u60 60) u124 124),Z907,Z907⟩,⟨Z1822,(R (R Z5735 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6678,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3769,Z7746,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z5429,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5998,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z6925 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z296 u72 72),(R Z4560 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1418,(R Z5524 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2318 109),Z6214,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3304 120),Z7180,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u76 Z546 76),Z5209,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5646,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2507 113),(R Z6528 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,(R (R Z7551 u64 64) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z960,Z5325,Z960,Z960⟩,⟨Z1857,(R Z5766 u103 103),Z1857,Z1857⟩,⟨Z2742,(R Z6724 u108 108),Z2742,Z2742⟩,⟨Z3854,(R Z7778 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4368,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5452,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2170,Z6050,Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z7001,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4620,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),Z5550,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6280,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5232 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,Z5675,Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z6568 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3663,Z7610,Z3663,Z3663⟩⟩,⟨⟨Z991,Z5354,Z991,Z991⟩,⟨Z1940,Z5801,Z1940,Z1940⟩,⟨(R u120 Z2775 120),Z6798,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3882,(R Z7816 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨Z1330,Z5474,Z1330,Z1330⟩,⟨Z2199,Z6102,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7060,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z455,(R (R Z4662 u60 60) u124 124),Z455,Z455⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5576,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2393 45),Z6392,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3451,(R Z7376 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5274 u60 60) u124 124),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1772,(R Z5709 u103 103),Z1772,Z1772⟩,⟨Z2575,Z6612,Z2575,Z2575⟩,⟨Z3729,(R (R Z7716 u92 92) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u93 Z1070 93),Z5376,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1970,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1970,Z1970⟩,⟨(R u120 Z2817 120),Z6840,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1088 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R (R Z5844 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2831,Z6848,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4457 u60 60) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1353,Z5480,Z1353,Z1353⟩,⟨Z2215,Z6120,Z2215,Z2215⟩,⟨(R Z3180 u64 64),Z7085,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4683 u60 60) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1533 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),(R Z6406 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3458,(R Z7490 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5284,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,Z5719,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6627 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3739,Z7733,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4301 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),Z5411,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2039 8),Z5960,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2933 113),Z6887,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R Z4523 u103 103),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1402,(R (R Z5507 u60 60) u124 124),Z1402,Z1402⟩,⟨(R (R Z2266 u12 12) u60 60),Z6172,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3258,(R Z7130 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z533 u12 12),Z5193,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1583 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2476 80),(R Z6494 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3506,Z7534,Z3506,Z3506⟩⟩,⟨⟨Z923,Z5312,Z923,Z923⟩,⟨Z1831,(R (R Z5744 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2673 116) 120),(R Z6688 u64 64),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,⟨Z3813,(R Z7752 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4336,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5436,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),Z6954,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4583,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1472 29),(R Z5534 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R Z7256 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z554,Z5216,Z554,Z554⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5655 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R Z7585 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z971,Z5333,Z971,Z971⟩,⟨(R u45 Z1873 45),(R (R Z5780 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2760 u56 56),Z6738,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3866,(R Z7795 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4388,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5457,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),Z6070,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,Z7011,Z3043,Z3043⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4632 u103 103),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1497 93),(R Z5559 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z6360 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3355,Z7353,Z3355,Z3355⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5246,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1751,(R Z5686 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6582,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3675,(R Z7689 u92 92),Z3675,Z3675⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5360 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1950,(R (R Z5814 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2780,Z6810,Z2780,Z2780⟩,⟨(R (R Z3963 u60 60) u124 124),(R (R Z7831 u64 64) u108 108),(R (R Z3963 u60 60) u124 124),(R (R Z3963 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1098 24),(R Z5392 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1984,Z5852,Z1984,Z1984⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z6856 u108 108),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩⟩,⟨⟨Z194,Z4465,Z194,Z194⟩,⟨(R Z1357 u92 92),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨Z3195,Z7091,Z3195,Z3195⟩⟩,⟨⟨Z495,(R (R Z4699 u60 60) u124 124),Z495,Z495⟩,⟨(R u29 Z1554 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6414,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3464,Z7498,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),(R Z5725 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6640 u108 108),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3759,Z7738,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1152 24),Z5419,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u8 Z2048 8),Z5980,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2952,(R Z6894 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z4542 u60 60) u124 124),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1408 u92 92),(R Z5513 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6190 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R Z7145 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z537 u12 12),Z5199,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1593 93),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6502 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩,⟨⟨Z929,Z5317,Z929,Z929⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨(R u49 Z2688 49),(R Z6708 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3821,(R Z7769 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4343,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1203 24),Z5442,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2146,(R Z6026 u64 64),Z2146,Z2146⟩,⟨Z2997,(R Z6984 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z340,Z4595,Z340,Z340⟩,⟨(R u93 Z1485 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6244,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3323,(R Z7265 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z558,Z5221,Z558,Z558⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5661,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6552,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7596 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z983,Z5338,Z983,Z983⟩,⟨(R u109 Z1905 109),(R Z5790 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z6744,Z2768,Z2768⟩,⟨Z3875,(R Z7800 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4396,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5462,Z1304,Z1304⟩,⟨Z2187,Z6082,Z2187,Z2187⟩,⟨(R Z3047 u124 124),(R Z7020 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4644 u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1501 29),(R Z5564 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6370,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,(R Z7361 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z742,Z5257,Z742,Z742⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6596,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3684,(R (R Z7698 u92 92) u108 108),Z3684,Z3684⟩⟩,⟨⟨Z1018,Z5366,Z1018,Z1018⟩,⟨Z1957,(R Z5822 u103 103),Z1957,Z1957⟩,⟨Z2802,(R Z6830 u92 92),Z2802,Z2802⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4276,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1999,(R (R Z5861 u60 60) u124 124),Z1999,Z1999⟩,⟨(R u120 (R u116 Z2878 116) 120),(R Z6862 u64 64),(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4492,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3208,(R Z7100 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z505,Z4708,Z505,Z505⟩,⟨(R u29 Z1565 29),Z5603,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2457 u16 16),(R Z6424 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3489,(R Z7519 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z883,(R (R Z5300 u60 60) u124 124),Z883,Z883⟩,⟨Z1818,(R Z5730 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3764,Z7743,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5425,Z1167,Z1167⟩,⟨(R u120 Z2073 120),Z5992,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2970 u60 60),Z6918,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z292,Z4548,Z292,Z292⟩,⟨Z1412,Z5521,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6204,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3298 120),(R Z7156 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u76 Z543 76),Z5206,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5638,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6514 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3589,(R Z7545 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z936,Z5321,Z936,Z936⟩,⟨Z1851,Z5759,Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z6721,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3825,Z7774,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4360 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5448,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨Z3016,Z6993,Z3016,Z3016⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4612 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z5544,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3331,Z7311,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5227 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1729,(R (R Z5669 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2520 113),Z6564,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3649,(R Z7605 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z988,(R (R Z5349 u60 60) u124 124),Z988,Z988⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨(R u120 Z2772 120),Z6793,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3879,Z7810,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4410 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,Z5466,Z1323,Z1323⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨Z3051,(R Z7042 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z5571,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),Z6384,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3422,(R Z7369 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z755 80),Z5266,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1763,(R (R Z5706 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R Z6602 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3716,(R Z7707 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5372,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1966,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1966,Z1966⟩,⟨(R Z2809 u56 56),(R Z6837 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4288,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R (R Z5405 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2032,(R (R Z5872 u60 60) u124 124),Z2032,Z2032⟩,⟨(R u49 Z2895 49),(R Z6867 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4504 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,(R (R Z5500 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2244,Z6156,Z2244,Z2244⟩,⟨(R Z3234 u64 64),(R (R Z7121 u92 92) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4726 u60 60) u124 124),Z525,Z525⟩,⟨(R u29 Z1569 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6436,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3498,(R Z7524 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z908,Z5305,Z908,Z908⟩,⟨Z1823,Z5737,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2660 116) 120),Z6680,(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,⟨Z3773,(R Z7747 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4331,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,Z5432,Z1194,Z1194⟩,⟨(R u109 Z2110 109),Z6000,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z6927,Z2989,Z2989⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4564,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1424,Z5526,Z1424,Z1424⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3305 120),Z7207,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u76 Z547 76),Z5211,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1659,(R (R Z5650 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,Z7559,Z3615,Z3615⟩⟩,⟨⟨Z967,Z5329,Z967,Z967⟩,⟨(R u116 Z1860 116),(R Z5767 u103 103),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2751,(R Z6730 u64 64),Z2751,Z2751⟩,⟨Z3855,(R Z7779 u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4372,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z5453,Z1254,Z1254⟩,⟨Z2171,(R Z6058 u92 92),Z2171,Z2171⟩,⟨Z3037,(R Z7002 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u8 Z354 8),(R Z4623 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1493 93),Z5552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6288,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z7344 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5233,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,(R (R Z5677 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6570,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3665,(R Z7611 u64 64),Z3665,Z3665⟩⟩,⟨⟨Z992,(R Z5355 u103 103),Z992,Z992⟩,⟨Z1943,(R (R Z5804 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R Z6799 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3884,(R Z7825 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4422,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1332,Z5475,Z1332,Z1332⟩,⟨Z2205,Z6106,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7061 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z459,(R (R Z4663 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1527 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z6396,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,(R Z7380 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5276,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1782,(R (R Z5714 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2586 49),Z6616,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3732,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5382 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1971,Z1971⟩,⟨(R u120 Z2818 120),(R Z6841 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4252,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1091,Z5388,Z1091,Z1091⟩,⟨Z1976,Z5846,Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R Z6849 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4458 u60 60) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1354 u92 92),(R Z5481 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2229,(R Z6126 u92 92),Z2229,Z2229⟩,⟨(R Z3181 u64 64),Z7086,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4684 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1535 93),Z5591,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6408 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,Z7491,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R (R Z5722 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z6628 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3741,(R Z7734 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4303 u60 60) u124 124),Z35,Z35⟩,⟨Z1146,(R (R Z5415 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6891,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4527,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1404,Z5510,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3259,Z7137,Z3259,Z3259⟩⟩,⟨⟨(R Z534 u12 12),Z5194,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1590 93),Z5624,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2477 80),(R Z6496 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3519,Z7537,Z3519,Z3519⟩⟩,⟨⟨Z924,Z5313,Z924,Z924⟩,⟨Z1833,Z5746,Z1833,Z1833⟩,⟨(R (R u116 Z2678 116) u124 124),Z6692,(R (R u116 Z2678 116) u124 124),(R (R u116 Z2678 116) u124 124)⟩,⟨Z3816,(R (R Z7753 u64 64) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4338 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5438,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z6014,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R Z6958 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u8 Z309 8),Z4584,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1476 29),Z5535,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R Z6232 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩,⟨⟨Z555,Z5217,Z555,Z555⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5656,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6542 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩,⟨⟨Z979,Z5334,Z979,Z979⟩,⟨(R u45 Z1885 45),(R (R Z5786 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2762 120),Z6739,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3868,(R Z7796 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4390 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),Z6072,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,Z7014,Z3044,Z3044⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1498 93),(R Z5560 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z7354,Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5253,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1753,(R (R Z5690 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6584,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3679,(R (R Z7690 u92 92) u108 108),Z3679,Z3679⟩⟩,⟨⟨(R u24 Z1001 24),Z5362,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1951,(R (R Z5815 u60 60) u124 124),Z1951,Z1951⟩,⟨Z2785,(R Z6811 u108 108),Z2785,Z2785⟩,⟨Z4190,Z7844,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4260,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1987,(R (R Z5854 u60 60) u124 124),Z1987,Z1987⟩,⟨(R u120 (R u116 Z2872 116) 120),Z6858,(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R Z5486 u103 103),Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z6134,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3205,Z7093,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4700 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1555 29),Z5597,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6416,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R Z7512 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5291 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),(R Z5726 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6648 u108 108),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3761,Z7739,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1154 24),Z5420,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2067,(R Z5986 u92 92),Z2067,Z2067⟩,⟨Z2963,(R Z6900 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4543 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1409 u92 92),Z5514,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6192 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u120 Z3292 120),Z7147,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u76 Z539 76),(R Z5200 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1594 93),(R Z5631 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),(R Z6504 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3575,Z7542,Z3575,Z3575⟩⟩,⟨⟨Z932,Z5318,Z932,Z932⟩,⟨(R u116 Z1847 116),(R Z5753 u103 103),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2693 49),(R Z6712 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3822,Z7771,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5445,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2150,(R Z6028 u64 64),Z2150,Z2150⟩,⟨(R Z2998 u124 124),(R Z6987 u92 92),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z343,Z4596,Z343,Z343⟩,⟨(R u93 Z1486 93),Z5540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6250 u92 92),Z2329,Z2329⟩,⟨Z3324,Z7269,Z3324,Z3324⟩⟩,⟨⟨Z564,Z5223,Z564,Z564⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6554,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,Z7597,Z3644,Z3644⟩⟩,⟨⟨Z984,Z5341,Z984,Z984⟩,⟨(R u109 Z1906 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z6747 u64 64),Z2769,Z2769⟩,⟨Z3876,(R Z7801 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4402,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5463,Z1307,Z1307⟩,⟨(R Z2188 u108 108),Z6084,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3048 u124 124),(R (R Z7021 u64 64) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4647 u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5565 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2381 u78 78),Z6372,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3395,Z7362,Z3395,Z3395⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5260 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1760,(R (R Z5699 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R Z6598 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3688,(R Z7703 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R u116 Z1019 116),Z5368,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1960,(R Z5823 u103 103),Z1960,Z1960⟩,⟨Z2804,(R Z6831 u92 92),Z2804,Z2804⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4280,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z2001,(R (R Z5866 u60 60) u124 124),Z2001,Z2001⟩,⟨(R u120 (R u116 Z2883 116) 120),(R Z6864 u108 108),(R u120 (R u116 Z2883 116) 120),(R u120 (R u116 Z2883 116) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4496,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R Z6142 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,(R Z7118 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4722 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1566 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6430,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3491,(R (R Z7521 u64 64) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z904,Z5301,Z904,Z904⟩,⟨Z1819,(R Z5731 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3765,Z7744,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,Z5426,Z1186,Z1186⟩,⟨(R (R Z2078 u72 72) u103 103),Z5994,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2978,Z6923,Z2978,Z2978⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4551,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1414,Z5522,Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6206 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3299 120),Z7165,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u76 Z544 76),Z5207,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u80 Z1642 80),(R (R Z5640 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2505 49),(R Z6520 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R Z7547 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z957,Z5322,Z957,Z957⟩,⟨(R u116 Z1854 116),(R Z5762 u103 103),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2731,Z6722,Z2731,Z2731⟩,⟨Z3830,(R Z7775 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4362,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5449,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2157,Z6046,Z2157,Z2157⟩,⟨Z3018,(R Z6994 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4615,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z5545,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6268 u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3333,Z7312,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5229,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1730,Z5671,Z1730,Z1730⟩,⟨(R u113 Z2521 113),(R Z6566 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,Z7607,Z3651,Z3651⟩⟩,⟨⟨Z989,Z5352,Z989,Z989⟩,⟨Z1936,(R (R Z5799 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u120 Z2773 120),(R Z6795 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3880,(R Z7811 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4411 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R (R Z5470 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2197,(R Z6098 u64 64),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7054,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z441 65),Z4656,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5572,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2385 45),Z6386,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,(R Z7370 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z759 80),(R Z5269 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z6604 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3719,(R Z7710 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z1042,(R Z5374 u103 103),Z1042,Z1042⟩,⟨Z1968,(R Z5830 u103 103),Z1968,Z1968⟩,⟨(R Z2810 u56 56),(R (R Z6838 u64 64) u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4222 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4292,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1142 u88 88),Z5407,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2034 8),Z5954,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2921 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4507,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,Z5501,Z1381,Z1381⟩,⟨Z2247,Z6164,Z2247,Z2247⟩,⟨(R Z3235 u64 64),(R Z7125 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z530,(R (R Z4727 u60 60) u124 124),Z530,Z530⟩,⟨(R u93 Z1580 93),Z5615,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,Z6440,Z2469,Z2469⟩,⟨Z3500,(R Z7530 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z920,Z5306,Z920,Z920⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2661 116) 120),Z6682,(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,⟨Z3774,(R Z7749 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5433,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6002 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6950,Z2990,Z2990⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4578 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1434 u12 12),(R (R Z5529 u60 60) u124 124),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3306,(R Z7240 u92 92),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z548 76),Z5212,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5651 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6534,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,(R Z7578 u92 92),Z3616,Z3616⟩⟩,⟨⟨Z968,Z5330,Z968,Z968⟩,⟨(R u116 Z1863 116),Z5768,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2754,Z6732,Z2754,Z2754⟩,⟨Z3856,(R (R Z7781 u64 64) u108 108),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4380,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5454,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨Z3038,Z7004,Z3038,Z3038⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4626 u103 103),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1494 93),Z5553,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6292 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3341,(R Z7345 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5234,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,Z5679,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6572,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3668,(R (R Z7617 u64 64) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u24 Z994 24),Z5356,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1946,Z5806,Z1946,Z1946⟩,⟨Z2777,Z6803,Z2777,Z2777⟩,⟨Z3885,(R (R Z7826 u64 64) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4432,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7066,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4664 u60 60) u124 124),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1528 93),Z5579,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z6398 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R (R Z7382 u64 64) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5279,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1783,Z5716,Z1783,Z1783⟩,⟨(R u49 Z2587 49),Z6620,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,(R Z7725 u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u93 Z1077 93),Z5383,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,(R Z5837 u103 103),Z1972,Z1972⟩,⟨(R u120 Z2820 120),Z6845,(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29202 ok29202)
