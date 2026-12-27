import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s30929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 891813886658396216) (lf 57349)) (node (lf 810742502000967812) (lf 6346391613663047041048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197728441) (lf 8264925065921484406828) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 1153059505128341552) (lf 15906676901) (lf 15906676901))) (node (node (lf 83572078723204) (lf 3342711) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060967) (lf 9371864807339775852568) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 6789068426640514777096) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7527136358968959959068) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 9372026965513663807564) (lf 7986667591) (lf 7986667591)) (node (lf 1103514964915290292) (lf 8707655917696434176020) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410069) (lf 864790095440904244) (lf 3825410069) (lf 3825410069)) (node (lf 1548459) (lf 7822284265248361283614) (lf 1548459) (lf 1548459)) (node (lf 1008927826794610844) (lf 137998642053140) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 8657969249) (lf 9445624768634053771300) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3350935) (lf 9445624786226239815748) (lf 1204363)) (node (lf 8486322024707295297670) (lf 112160387203096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 7896071249239915102252) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1062957274601717828) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 3506559) (lf 13758472331) (lf 13758472331)) (node (lf 131404458746023) (lf 7822131141761518780444) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062962225558880396) (lf 8265096207105371308084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 9445525674049088651272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 864777994370547742) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 8855401011470265925660) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130500272620437512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 8560027923010472411158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101165338624136) (lf 918841539252813888) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575917) (lf 8855446048566051340318) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 792723704772952100) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 828753596270444582) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 8707908146763358076998) (lf 13221568645)) (node (lf 59926672416781) (lf 6641611576436974796824) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 1153059506604736582) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997189164187654) (lf 864774695835664408) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106114751783085) (lf 6420241642551826022428) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583965261) (lf 9371864823832450269238) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 9445777875628221857800) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84023517546404981246148614) (lf 12215148598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 6641602572536254922782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 738675560435449868) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140753999036600) (lf 9445615753738217619478) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1302559) (lf 1080976068271767619) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 1153011674963247140) (lf 876647) (lf 876647)) (node (lf 3326223) (lf 8707691961886615994416) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764917767) (lf 3359083) (lf 9445795942803289505896) (lf 4764917767)) (node (lf 130304812916909) (lf 9371756720948718764056) (lf 130304812916909) (lf 130304812916909)) (node (lf 860241) (lf 7822284274044454305838) (lf 860241) (lf 860241)) (node (lf 132507057823917) (lf 1153059508886437992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879440525) (lf 774708756574732316) (lf 11879440525) (lf 11879440525)) (node (lf 12282388627) (lf 8264925057125391384604) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 9371900858127027437632) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 828740402130911246) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 864785690951942188) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 8855220868584682405918) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 85221681266702) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 792723699739787300) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6510092317) (lf 1144046257687216240) (lf 6510092317) (lf 6510092317)) (node (lf 12819292319) (lf 139650862661696) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1153059504457252902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1071953475720052784) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 1062950674377605176) (lf 286739)) (node (lf 1368103) (lf 7084261376612771282968) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 7822230229749414133804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 138001057972280) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 8855256909476329340980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114734831) (lf 8707538817509052563464) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801187861) (lf 1144000075715338268) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 9371954912317672259668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386258998) (lf 8560172037099036901396) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 204809) (lf 1080962877555081268) (lf 204809) (lf 204809)) (node (lf 1564843) (lf 9371810767442782191646) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1153059503249293332) (lf 8523604055) (lf 8523604055)) (node (lf 17249067233) (lf 1098968476817162276) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1153029265336959044) (lf 1089541)) (node (lf 11745468587) (lf 131951596797976) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 7822338316140471222316) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 1130538759554515012) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 734173610880778264) (lf 11610988677) (lf 11610988677)) (node (lf 8781442908838841073806) (lf 9371657643955939688476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040681671) (lf 8855401024664405458996) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913489) (lf 9445561702846107680776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 954852741804097566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 9372026939125384740892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794711) (lf 891797947497889800) (lf 794711) (lf 794711)) (node (lf 16577896633) (lf 9445480645749396258838) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302683) (lf 963877535526600768) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 98967589650476) (lf 4094074909) (lf 4094074909)) (node (lf 8657838161) (lf 891802896575283236) (lf 8657838161) (lf 8657838161)) (node (lf 3482023) (lf 8707745999584586399782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 1062977062656868432) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 7822203197156533583896) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 663623) (lf 7527082325669036064814) (lf 663623) (lf 663623)) (node (lf 1941613) (lf 138004547862608) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 954852741401444376) (lf 1171595) (lf 1171595)) (node (lf 12953460909) (lf 7527046286976412385308) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 9371909859828724056118) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 9445831918823750402056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118207768879251) (lf 13691805772) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7822194193255813709854) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130500272888872972) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1062931982679932950) (lf 2056427) (lf 2056427))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 131953475846196) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 882796796832153638) (lf 1925349) (lf 1925349)) (node (lf 3326231) (lf 9445561724836340236336) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 8264961083723387158552) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 7822338317239982850094) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 1130537662727225452) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9530605704) (lf 810737553593761820) (lf 9530605704) (lf 9530605704)) (node (lf 1482805) (lf 7527082315773431414812) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 8855446067257749012544) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 1044913185855504398) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 963864884029186092) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 7822230222052832739358) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1153059502846640142) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 8560118002699601379364) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 6346382606463792283672) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 131955086458956) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 96762392346651) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 9445777897618454413360) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8781695115361749106744) (lf 1138821)) (node (lf 10847144912192639614982) (lf 8264852997332330070040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620096901296) (lf 9371756731943835041836) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 1153022670079524920) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 9371954879332323426328) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 7896071253637961613364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 9002749773083725561864) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 774708756708950046) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 8265060165114212745244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 1107966880113098772) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 864791194952532022) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 8855355976573503766558) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 1130511268676403222) (lf 1843423) (lf 1843423)) (node (lf 141304358772929) (lf 9076843009546522525732) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 9003074065242245660740) (lf 4630585349)) (node (lf 15772016811) (lf 6715389545532692463640) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878448541828) (lf 9371864818334892130348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1621357445551800420) (lf 138001997496390) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13758734477) (lf 774708756306296856) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 16040648847) (lf 7527136373262611120182) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695729) (lf 8707745983091911983112) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 1080953531370700830) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 105563719991326) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256153) (lf 1130531058946473992) (lf 6510256153) (lf 6510256153)) (node (lf 17248985321) (lf 9076590800270807924758) (lf 17248985321) (lf 17248985321))) (node (node (lf 1946329101) (lf 1080969471201927232) (lf 1946329101) (lf 1946329101)) (node (lf 499741) (lf 117659287601196) (lf 499741) (lf 499741)) (node (lf 15101313244) (lf 1130531060825522212) (lf 15101313244) (lf 15101313244)) (node (lf 3260681) (lf 1062940778772955174) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1099008059235991632) (lf 1105927)) (node (lf 97318390292645) (lf 9371729699350954491928) (lf 97318390292645) (lf 97318390292645)) (node (lf 581641) (lf 8855247898978539700270) (lf 581641) (lf 581641)) (node (lf 7584194605) (lf 140747891277904) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745353871) (lf 1080947480969371672) (lf 11745353871) (lf 11745353871)) (node (lf 1080969475564880044) (lf 8855211860285916020764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856689) (lf 9445624755439914237964) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 9371720695450234617886) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 137998105182220) (lf 2056415) (lf 2056415)) (node (lf 1711438234930348092) (lf 9076861016248450646038) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 2080612377) (lf 1008923975214694486) (lf 2080612377) (lf 2080612377)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 137999850012710) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8707746005082144538672) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 7822284261949826400280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 7896161322331974303790) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 11812307080) (lf 878307490923020316) (lf 11812307080) (lf 11812307080)) (node (lf 64324987412517) (lf 8855247889082935050268) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 8265096220299510841420) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1152999578523009038) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1144008871808360492) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 9371756724247253647390) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 792718756500865044) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 8707745998485074772004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 4362575929) (lf 123159664394326) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 1130531061630828592) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 9445804919216218685488) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 9445831945212029468728) (lf 1138823)) (node (lf 819750800901554310) (lf 95667712540696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 8855256905078282829868) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 107762542051396) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403519221927) (lf 6420178592157042720796) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 7896125296833490157620) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 810737553727979550) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 8265096193911231774748) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 698136016694919176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 9003083046053221351444) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122707067016) (lf 1080963977066709046) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056347) (lf 8855392005370522796062) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1130538756467507222) (lf 17114587351) (lf 17114587351)) (node (lf 141303419248833) (lf 8707655927592038826022) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 1044943972181082182) (lf 4630814725)) (node (lf 24741897609229) (lf 7895981166252251250712) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 9371900847131911159852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1130534361642156102) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 810731500307120152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 117658213859356) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783528078) (lf 8855301946572114755638) (lf 130856783528078) (lf 130856783528078)) (node (lf 70926084153425) (lf 9445624753240890982408) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 47830836387863) (lf 11544059948) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1130537656016338952) (lf 761931) (lf 761931)) (node (lf 140753999134952) (lf 8781478923887937257494) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 990878240020267148) (lf 954875276826345539) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 105564793733166) (lf 12685058221) (lf 12685058221)) (node (lf 17181712604) (lf 1130534359360454692) (lf 17181712604) (lf 17181712604)) (node (lf 3260685) (lf 9445795906519405789222) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1153055653616320592) (lf 1543626759)) (node (lf 103915728511141) (lf 7822230218754297856024) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436383241) (lf 8264961095818015064110) (lf 5436383241) (lf 5436383241)) (node (lf 132507057873101) (lf 1071984265065775208) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222795) (lf 711654507528044572) (lf 11745222795) (lf 11745222795)) (node (lf 7717969971) (lf 7084333436405832597532) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 9371864829330008408128) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 7527055295275178770462) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 70927023792239) (lf 8560036937906308562980) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 6509813785) (lf 1144031961552699459) (lf 6509813785) (lf 6509813785)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9076689893756261417008) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3162487) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 9371810764144247308312) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 8265105211006091182126) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 9445363544462503018504) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 954848888547205148) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7822239228152575868956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 8855401037858544992332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662517) (lf 7231871355800711905300) (lf 16443662517) (lf 16443662517))) (node (node (lf 204823) (lf 954858789453594670) (lf 204823) (lf 204823)) (node (lf 417835) (lf 8264961087021922041886) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 882790749048438804) (lf 15101304989) (lf 15101304989)) (node (lf 8658083905) (lf 8707755005684329529380) (lf 8658083905) (lf 8658083905))) (node (node (lf 88255274414894044026257412) (lf 8264843990133075312664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575985) (lf 139654083887216) (lf 8657575985) (lf 8657575985)) (node (lf 15638241477) (lf 1130534360165761072) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 8560172056890246201400) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 9002902921859335503928) (lf 155653)) (node (lf 1026915284114751620) (lf 6420178589958019465240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728433) (lf 8855220876281263800364) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 882806692436803640) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 8265096191712208519192) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 9372026949020989390894) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 9445399573259522048008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 7822284264148849655836) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839052823) (lf 8855401042256591503444) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 9445525680646158417940) (lf 2023543) (lf 2023543))) (node (node (lf 204821) (lf 864790088998453300) (lf 204821) (lf 204821)) (node (lf 1548443) (lf 7896071241543333707806) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135)) (node (lf 8657969217) (lf 1044925280483409956) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1044942872669454404) (lf 1335435)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3539327) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 8855392017465150701620) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 828737103596027912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 878307491057238046) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 9371909845535072895004) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510272597) (lf 1130504670667014152) (lf 6510272597) (lf 6510272597)) (node (lf 9372058511608756486326) (lf 6494001593950499291158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 954868679756505152) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 9371954882630858309662) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 9076861042636729712710) (lf 10000375941)) (node (lf 59926403915789) (lf 6715398552731947221016) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399685) (lf 9371954890327439704108) (lf 5436399685) (lf 5436399685)) (node (lf 16040943819) (lf 127553751547984) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215997190170861574) (lf 878307490654584856) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11879702701) (lf 6641602571436743295004) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 8265096208204882935862) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 9076861008551869251592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546408279848181766) (lf 12886237248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 140753864818872) (lf 891795194960723990) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 2080563215) (lf 1144026463994478659) (lf 2080563215) (lf 2080563215)) (node (lf 4362592311) (lf 112162266251316) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 1153059504323035172) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 8781478938181588418608) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 9445804952201567518828) (lf 4765048839)) (node (lf 130304007577741) (lf 7084369463003828371480) (lf 130304007577741) (lf 130304007577741)) (node (lf 663561) (lf 7896071250339426730030) (lf 663561) (lf 663561)) (node (lf 132507057627309) (lf 1071986461069115419) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879440521) (lf 774704902311346204) (lf 11879440521) (lf 11879440521)) (node (lf 16308953267) (lf 8855220867485170778140) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 8265105220901695832128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 8560172033800502018062) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 918828892922937388) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 9371729702649489375262) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 137998239399950) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 8560081973902582349860) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6510092313) (lf 1144046255204073539) (lf 6510092313) (lf 6510092313)) (node (lf 17114325175) (lf 116561923440716) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1130504673351368752) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1153018270220681264) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 1071957873766563896) (lf 548883)) (node (lf 10846928735012479320070) (lf 7526983234382605828120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151800) (lf 7896017206044386557996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130531062167699512) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 8855401009271242670104) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 9371765743541136310324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735727) (lf 9445408580458776805384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 9371810766343270563868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 9372026969911710318676) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 9445615752638705991700) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 466969) (lf 1080962874132160564) (lf 466969) (lf 466969)) (node (lf 1564827) (lf 7822338308443889827870) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130493676490096662) (lf 6376054815) (lf 6376054815)) (node (lf 17249067201) (lf 1107975676206120996) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3195205) (lf 8707908145663846449220) (lf 872488965)) (node (lf 11611234443) (lf 139648178307096) (lf 11611234443) (lf 11611234443)) (node (lf 117111747289221) (lf 7896125292435443646508) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1153029265336860699) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 711652308504789016) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651726) (lf 94568469331996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 8855446060660679245876) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913457) (lf 7305793433487435923464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822122132367603810436) (lf 954849988058832926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730988573316399126) (lf 94568603549726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510272537) (lf 1130512367248523272) (lf 6510272537) (lf 6510272537)) (node (lf 17249001705) (lf 6789194535126662774806) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269907) (lf 1008911880586788928) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 105564659515436) (lf 499765) (lf 499765)) (node (lf 794705) (lf 1130512369127571492) (lf 794705) (lf 794705)) (node (lf 3514795) (lf 9445615762534310641702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1071984262045827152) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 7895990173451506008088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094343) (lf 7822230230848925761582) (lf 7047094343) (lf 7047094343)) (node (lf 62129722712141) (lf 138004682096720) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10671480967) (lf 954846689523949592) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607917) (lf 7822194192156302082076) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 8855446061760190873654) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 738667310071709708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87421443301511) (lf 14228414548) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 7895981169550786134046) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 8658002029) (lf 1098960780235767830) (lf 8658002029) (lf 8658002029))) (node (node (lf 999903581552459926) (lf 1080980469741125716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 105565330604086) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7305793455477668479024) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 8855256894083166552088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 7896125293534955274286) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218401956012) (lf 1108015261108060268) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96766553849992) (lf 819744752848519196) (lf 96766553849992) (lf 96766553849992)) (node (lf 31339638579237) (lf 7822230220953321111580) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 1071934784022380558) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 1080958479508570156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 7896017198347805163550) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 1130485979774369812) (lf 761941) (lf 761941)) (node (lf 9445881521099734106302) (lf 7305793448880598712356) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351843) (lf 6420169582758764707864) (lf 1351843) (lf 1351843)) (node (lf 9371810785588483047582) (lf 117661971955796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852630117) (lf 96767425773616) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 8781713125362212110384) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 9003074058645175894072) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8855148807692109463576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1153059505665212472) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217674763) (lf 3506557) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403519221931) (lf 9372026936926361485336) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 8265006135112823734324) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 9445471630853560107016) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 774706001822973982) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 8855355975473992138780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 9372026976508780085344) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880247) (lf 1153002877057892372) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462601) (lf 864791188510081078) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 9371864810638310735902) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1130512368188047382) (lf 17114603743) (lf 17114603743)) (node (lf 17248952545) (lf 9445795905419894161444) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 9076861041537218084932) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7084324427007554584600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276495052932) (lf 7896161321232462676012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145191) (lf 1044943975603830854) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049477) (lf 774702703288090648) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 105563585773596) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528134) (lf 7822284278442500816950) (lf 130856783528134) (lf 130856783528134)) (node (lf 70926084186193) (lf 9445615746041636225032) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957885309060) (lf 1080950779504255006) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 112160789856286) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 1062934733338279944) (lf 696345) (lf 696345)) (node (lf 17248985273) (lf 9445525681745670045718) (lf 17248985273) (lf 17248985273))) (node (node (lf 85837127663780156267462668) (lf 1144019869408149568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1062939682415673380) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 1071947978161913894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1108015258624950352) (lf 1006706695)) (node (lf 97318390292621) (lf 6715425574329711493144) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047012361) (lf 9371756733043346669614) (lf 7047012361) (lf 7047012361)) (node (lf 62129722466349) (lf 140754333728848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1302671) (lf 1144003925751349272) (lf 1302671) (lf 1302671)) (node (lf 1466419) (lf 9371720694350722990108) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 1152998479011381260) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118207768879239) (lf 16107462768) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405154423445291032) (lf 6641611579735509680158) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 1711438234393477180) (lf 9445795897723312766998) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 4362330141) (lf 1008923977362178134) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9445615768031868780592) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 7896071238244798824472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 8265096203806836424750) (lf 1925323) (lf 1925323)) (node (lf 69826572574827) (lf 1153055653616320539) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 918820090991370268) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9371756723147742019612) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 8855392030659290234956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 9003074035555431710734) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 810743601377476654) (lf 31337759301653) (lf 31337759301653)) (node (lf 499739) (lf 7527091324072197799966) (lf 499739) (lf 499739)) (node (lf 761885) (lf 1130500273425743892) (lf 761885) (lf 761885)) (node (lf 2105473) (lf 9445615761434799013924) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 7526974227183351070744) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 131955757547606) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 1062946276330831899) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 9445840948013237714992) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 891820483728162884) (lf 1204359)) (node (lf 1035927981531652258) (lf 98966247473176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 9371765739143089799212) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 138001863278660) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458762415) (lf 6641539521041959993372) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629901) (lf 8265060178308352278580) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 9445480638052814864392) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108525703317) (lf 810734798842003486) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508531) (lf 8855392004271011168284) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951382) (lf 1130493675550572552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 9445831925420820168724) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165338640532) (lf 1144014371850010678) (lf 101165338640532) (lf 101165338640532)) (node (lf 9224227824150015983770) (lf 9371900839435329765406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1153059503383511062) (lf 14967038111) (lf 14967038111)) (node (lf 1157564758318907584) (lf 9076590809066900946982) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 1062958370958999622) (lf 9463472261)) (node (lf 59926403964965) (lf 8264916047727113371672) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 8265105209906579554348) (lf 15503909063) (lf 15503909063)) (node (lf 13355938164705535279146) (lf 1130537660177088582) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1171471) (lf 819744752580083736) (lf 1171471) (lf 1171471)) (node (lf 1369155862660497452) (lf 123155772080156) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130856783495310) (lf 9371810780636921724982) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129454063665) (lf 1044909887320621064) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 131951999451166) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 1130538755527983112) (lf 761883) (lf 761883)) (node (lf 1153056760913526968) (lf 7305793441184017317910) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990895282651873428) (lf 963882476215304259) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 116559910174766) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130537657895387172) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 7305739412282139934768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 8781713156148537688168) (lf 2617368583)) (node (lf 97318390243469) (lf 7896017195049270280216) (lf 97318390243469) (lf 97318390243469)) (node (lf 860229) (lf 8855256906177794457646) (lf 860229) (lf 860229)) (node (lf 132507057873069) (lf 1130534363923857512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 878288799225069596) (lf 10671480967) (lf 10671480967)) (node (lf 12282405043) (lf 7527055294175667142684) (lf 12282405043) (lf 12282405043)) (node (lf 7852433477) (lf 7896161332227578953792) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731837104) (lf 747675608838094862) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 7822203200455068467230) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 14093889002893308969022) (lf 9445480653445977653284) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 6510092319) (lf 1080987066810892384) (lf 6510092319) (lf 6510092319)) (node (lf 12953575583) (lf 117660629778496) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130537658029604902) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9445624775231123537968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188963496369373188) (lf 3211639) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189349391) (lf 7822338305145354944536) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 8855401021365870575662) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995246) (lf 7231763262812585050120) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7896026204447548293148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 9371909871923351961676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 747678907372978196) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 8855256897381701435422) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832804045) (lf 891797948303196180) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743073) (lf 8781541981979301953572) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 99517413499013) (lf 8855139800492854706200) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 6715398563727063498796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241445) (lf 1107982273275625499) (lf 15638241445) (lf 15638241445)) (node (lf 3178801) (lf 8707746009480191049784) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 9445624779629170049080) (lf 90119)) (node (lf 1026919682161262724) (lf 6641539518842936737816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197695665) (lf 9371729710346070769708) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 1130511270958104632) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 8855392002071987912728) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 7896026217641687826484) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 6493929528659879837704) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 1080949679992627228) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7896071240443822080028) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 9371909876321398472788) (lf 7986667543) (lf 7986667543)) (node (lf 69826975031351) (lf 7231952420594004721684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677893641) (lf 918833290969448500) (lf 1677893641) (lf 1677893641)) (node (lf 2056381) (lf 8265006123018195828766) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1062934734143586324) (lf 8523620447) (lf 8523620447)) (node (lf 8657838145) (lf 1062939679261327396) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1062957271447371844) (lf 1335443)) (node (lf 3154485291) (lf 117657945423896) (lf 3154485291) (lf 3154485291)) (node (lf 5704884293) (lf 8855301941074556616748) (lf 5704884293) (lf 5704884293)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 734172511369134104) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 8264852999531353325596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 9371900851529957670964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 8707691939896383438856) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 918821190502998046) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 8855446047466539712540) (lf 65424633159703) (lf 65424633159703)) (node (lf 712789) (lf 882790748243132424) (lf 712789) (lf 712789)) (node (lf 17249001717) (lf 7231871356900223533078) (lf 17249001717) (lf 17249001717))) (node (node (lf 253979) (lf 954870336271843392) (lf 253979) (lf 253979)) (node (lf 532541) (lf 9372026940224896368670) (lf 532541) (lf 532541)) (node (lf 794719) (lf 1130504672546062372) (lf 794719) (lf 794719)) (node (lf 3416479) (lf 882796791798988838) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 9445795924111591833670) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 7084333434206809341976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 581701) (lf 9372026947921477763116) (lf 581701) (lf 581701)) (node (lf 16040943787) (lf 138004279394384) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 918817891968114712) (lf 10671480971) (lf 10671480971)) (node (lf 12953460911) (lf 6715389547731715719196) (lf 12953460911) (lf 12953460911)) (node (lf 7584096337) (lf 8265105215404137693238) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363565) (lf 9445795890026731372552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301523) (lf 13087801408) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 7084324430306089467934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 747682759690207244) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 8560181045397803286550) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 963886874261880899) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 116560312827956) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1130500274633703462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 9002839867066505691184) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3260783) (lf 9445831973799331790956) (lf 9597689991)) (node (lf 130304812884133) (lf 7527091320773662916632) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094281) (lf 8265006131814288850990) (lf 7047094281) (lf 7047094281)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879424137) (lf 783715955829489692) (lf 11879424137) (lf 11879424137)) (node (lf 16308920467) (lf 9371729701549977747484) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 8855401031261475225664) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679219) (lf 891790796914212878) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 918841537910636588) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 7084360459103108497438) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 1130531059349127182) (lf 794717) (lf 794717)) (node (lf 141304358887615) (lf 7305739405685070168100) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1297089471254331416) (lf 5829873772398985314328) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 117661435084876) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 882802294390292528) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 8707908134668730171440) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 1098979471933440056) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 7822131139562495524888) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151792) (lf 8264952087519248678956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 1130537659237564472) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 9371909843336049639448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 6493992579054663139336) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657363) (lf 10603749406) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 7822338307344378200092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086115580952630) (lf 1044916484390387732) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3825410057) (lf 1144013272338382900) (lf 3825410057) (lf 3825410057)) (node (lf 2056383) (lf 7896125284738862252062) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 1130494776001740822) (lf 8523603999) (lf 8523603999)) (node (lf 141304358904033) (lf 1153011673150914596) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8781695121958818873412) (lf 1409359877)) (node (lf 15772000427) (lf 6420241640352802766872) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964839618) (lf 8265060173910305767468) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 1153059506470518852) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 10939990040) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959783715618958) (lf 95667980976156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845511) (lf 9371954894725486215220) (lf 16040845511) (lf 16040845511)) (node (lf 62129856716849) (lf 882780299124572168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 963857187447791646) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 95668115193886) (lf 101717107859607) (lf 101717107859607)) (node (lf 712729) (lf 85221278613512) (lf 712729) (lf 712729)) (node (lf 17249001657) (lf 7305703369191469744150) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 1056865) (lf 90170356006948) (lf 1056865) (lf 1056865)) (node (lf 3547567) (lf 891803991053746214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 1153049056546455632) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 8264925054926368129048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436399625) (lf 7896017207143898185774) (lf 5436399625) (lf 5436399625)) (node (lf 7315742797) (lf 138005084799056) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222791) (lf 963853888912908312) (lf 11745222791) (lf 11745222791)) (node (lf 16174686381) (lf 7895981168451274506268) (lf 16174686381) (lf 16174686381)) (node (lf 16309199059) (lf 9371954895824997842998) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363505) (lf 8560027917512914272268) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615985504407) (lf 14362632278) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 8264916051025648255006) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 1711438234930479196) (lf 1153003976569520150) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 999903581552459918) (lf 1080980466318344259) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 112162400469046) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 882802289357127728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 9371765728147973521432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 8265060175009817395246) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 1130538762238869612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11812323468) (lf 864780749122306076) (lf 11812323468) (lf 11812323468)) (node (lf 64325255864371) (lf 7896017197248293535772) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 9372026958916594040896) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 1098956382189256718) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 1080958476085649452) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992472) (lf 8264952079822667284510) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 1130493676355878932) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 882795692287361060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 6641530511643681980440) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 138000521101360) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 9003074054247129382960) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 9445795916415010439224) (lf 1335429)) (node (lf 100617059360903) (lf 9371657641756916432920) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 7896026213243641315372) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 891820488761327684) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674757) (lf 3539325) (lf 42334217674757) (lf 42334217674757)) (node (lf 105015240155303) (lf 86871887822876) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 8855301945472603127860) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 7231871349203642138632) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670547) (lf 783715955963707422) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 9371864809538799108124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 698134917183275016) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 8781713109969049321492) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094446217) (lf 918834390481076278) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 7896161313535881281566) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 137998776270870) (lf 15101321375) (lf 15101321375)) (node (lf 17248952513) (lf 6789194543922755797030) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 9445795923012080205892) (lf 2483200005)) (node (lf 1417261) (lf 7527046284777389129752) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145189) (lf 1130531063107223622) (lf 16175145189) (lf 16175145189))) (node (node (lf 112710479093893) (lf 783715955561054232) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695688749) (lf 112160655638556) (lf 62125695688749) (lf 62125695688749)) (node (lf 122059348295822) (lf 7896071254737473241142) (lf 122059348295822) (lf 122059348295822)) (node (lf 70926084186161) (lf 891787498379329544) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 794649) (lf 1130533257969762312) (lf 794649) (lf 794649)) (node (lf 16443580601) (lf 828744800177422358) (lf 16443580601) (lf 16443580601))) (node (node (lf 103914386137229) (lf 1144019866924638272) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 1130533259848810532) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 1098969576328790054) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1153051255569743952) (lf 1543577607)) (node (lf 130304007577771) (lf 7084360455804573614104) (lf 130304007577771) (lf 130304007577771)) (node (lf 663621) (lf 7084369475098456277038) (lf 663621) (lf 663621)) (node (lf 7315497005) (lf 1062977065811017832) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433743) (lf 1143997876692082712) (lf 1433743) (lf 1433743)) (node (lf 3691421747) (lf 6641611578635998052380) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 8265060184905422045248) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314353) (lf 7305649321597894688782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782161559) (lf 17046986878) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405158271937331224) (lf 6715398556030482104350) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 1711431637323710524) (lf 7305658340891777351716) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6509813789) (lf 1080981569252753494) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 139650191573046) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 891809488611885104) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 8265006119719660945432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 8855392014166615818286) (lf 1663115) (lf 1663115)) (node (lf 62129856929839) (lf 1153059509691744372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 7084369465202851627036) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 9371900864724097204300) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724904574675183108148) (lf 9445795893325266255886) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910037) (lf 819750800632234030) (lf 1677910037) (lf 1677910037)) (node (lf 516147) (lf 7822239229252087496734) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1130504671472320532) (lf 15101305045) (lf 15101305045)) (node (lf 8658083953) (lf 891802891542118436) (lf 8658083953) (lf 8658083953))) (node (node (lf 10773348923200854310916) (lf 7822122132363240767512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 70922862534705) (lf 131956428636256) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 1062946279485440048) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 7305793459875714990136) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 8560181070686570725444) (lf 1335431)) (node (lf 1035923583015338118) (lf 100065759117336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246859) (lf 3441023) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971431) (lf 7084261378811794538524) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 8855355988668131672116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017710) (lf 6789194527430081380360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190661) (lf 819744752982736926) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 9371900838335818137628) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 1130494775062216712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 7305649325995941199894) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 918839888039215168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 8265105202209998159902) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 9445525690541763067942) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 1098987168514834502) (lf 10000343173)) (node (lf 26941055082509) (lf 8855211858086892765208) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 8855401020266358947884) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1130538759688732742) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750407) (lf 819738699561877528) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369155863667154990) (lf 131951865233436) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1071978770662473870) (lf 7896125297933001785398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 111225898279995991999184944) (lf 1152996279988125704) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447049751) (lf 11678277678) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 139648580960286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 1153059502443986952) (lf 778315) (lf 778315)) (node (lf 140753999134904) (lf 882787995705966614) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 990895282651873420) (lf 1008918479804039244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 123156980039726) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 1130538757407031332) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 828759093828583472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 9003074085033454960744) (lf 4764852231)) (node (lf 130304007577765) (lf 8264952076524132401176) (lf 130304007577765) (lf 130304007577765)) (node (lf 565257) (lf 9371765740242601426990) (lf 565257) (lf 565257)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745353871) (lf 10940022812) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 7822203199355556839452) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 8265096213702441074752) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731804336) (lf 792711605111881742) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 100615985488007) (lf 810742495423397932) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 7895990176750040891422) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1130493675953225742) (lf 1663131) (lf 1663131)) (node (lf 14093889002893308837950) (lf 7231916400593078714404) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 4362313753) (lf 1080987068958376032) (lf 4362313753) (lf 4362313753)) (node (lf 17114341567) (lf 123158187999296) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1130538757541249062) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1044931877553176624) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060971) (lf 7896125281440327368728) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710733) (lf 9371909855430677545006) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584177088541540398) (lf 9445372551661757775880) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 8264961085922410414108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 8855446073854818779212) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547829) (lf 6789194534027151147028) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910025) (lf 1080959579020197934) (lf 1677910025) (lf 1677910025)) (node (lf 1564861) (lf 9371765731446508404766) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1130512368053829652) (lf 14832803997) (lf 14832803997)) (node (lf 70927023743041) (lf 9002902910864219226148) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229502117) (lf 9371648634557661675544) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 7822203208151649861676) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1153018270220419099) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 9002893914660080746552) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 1044936275599687736) (lf 155659)) (node (lf 8412526040113556504708) (lf 6715326495137909162008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 7527082324569524437036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 1130512370469748792) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 9371900836136794882072) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 675614716265152520) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 1144003926019784732) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 8265006121918684200988) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 8855446078252865290324) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390102) (lf 882786896194338836) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3825410069) (lf 963869282075697204) (lf 3825410069) (lf 3825410069)) (node (lf 1564851) (lf 8855301933377975222302) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1130537656821645332) (lf 6510338079) (lf 6510338079)) (node (lf 17249067249) (lf 1071946878650286116) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1098986069003206724) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 123155503644696) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943859833552900) (lf 9371810775139363586092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 702645109250031640) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959783715651750) (lf 8855148809891132719132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097415308) (lf 8265105214304626065460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084202601) (lf 9002839845076273135624) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136348821) (lf 918841536971112478) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 9371954881531346681884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 1130511267736879112) (lf 5839167513) (lf 5839167513)) (node (lf 16577896681) (lf 747680006884605974) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286299) (lf 963875879145463872) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 8657838175) (lf 1130511269615927332) (lf 8657838175) (lf 8657838175)) (node (lf 3449251) (lf 8560172046994641551398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 9445831952908610863174) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 7527055291976643887128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4765294601) (lf 7084360467899201519662) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234301610) (lf 129752774836304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 918841536568459288) (lf 11745222795) (lf 11745222795)) (node (lf 16174686383) (lf 7084324429206577840156) (lf 16174686383) (lf 16174686383)) (node (lf 1513271053890756684) (lf 8855401025763917086774) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107185) (lf 9445804897225986129928) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615582834835) (lf 13691543628) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 7527046288075924013086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 792718755963994124) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1044917583902015510) (lf 2056435) (lf 2056435))) (node (node (lf 855771350710796430) (lf 963886881576763476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1130504672680280102) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 9076626843361478115376) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7896026202248525037592) (lf 130303739076749) (lf 130303739076749)) (node (lf 860169) (lf 9371810776238875213870) (lf 860169) (lf 860169)) (node (lf 1080994218402152652) (lf 1099008061853302892) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96766553849992) (lf 783712101566103580) (lf 96766553849992) (lf 96766553849992)) (node (lf 8929043885775664726162) (lf 7084360458003596869660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 9371909865326282195008) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 8560181040999756775438) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 954857684640227372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 7527082316872943042590) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 1062934733740933134) (lf 6510321693) (lf 6510321693)) (node (lf 140204310257855) (lf 828752496758816804) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 123158993305676) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1130511270421233712) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8781695110963702595632) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1153022668267192376) (lf 1106053)) (node (lf 10847144907794593103878) (lf 7895918115857467949080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231119024) (lf 8855247897879028072492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986815079) (lf 1130538758749208632) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 8855446045267516456984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 7822284277342989189172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718443) (lf 738665111048454152) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 7896125283639350624284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 9371954913417183887446) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 1062930883168305172) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122774184073) (lf 1144013269854871604) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 8265060166213724373022) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1130504671606538262) (lf 15101321431) (lf 15101321431)) (node (lf 141304358904001) (lf 8781695104366632828964) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 9445777908613570691140) (lf 2483101701)) (node (lf 11745452171) (lf 6641602569237720039448) (lf 11745452171) (lf 11745452171)) (node (lf 954875284410613892) (lf 8855355984270085161004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 108862053679174) (lf 1908841) (lf 1908841))) (node (node (lf 13758603405) (lf 13087473688) (lf 13758603405) (lf 13758603405)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 9372026952319524274228) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695761) (lf 8560172030501967134728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 1008895937332641822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 100066161770526) (lf 135802102669479) (lf 135802102669479)) (node (lf 794709) (lf 137997836746760) (lf 794709) (lf 794709)) (node (lf 16577798329) (lf 8707655918795945803798) (lf 16577798329) (lf 16577798329))) (node (node (lf 1286173) (lf 1080969474624847936) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 116559775957036) (lf 499757) (lf 499757)) (node (lf 140752589668572) (lf 137999715794980) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178761) (lf 1044926379995037734) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 1071986461069115472) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 8855220865286147522584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 860231) (lf 8264952088618760306734) (lf 860231) (lf 860231)) (node (lf 7584194637) (lf 138005219033168) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171591) (lf 1080953530968047640) (lf 1171591) (lf 1171591)) (node (lf 16174817457) (lf 8264916049926136627228) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 9372026953419035902006) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 8560172032700990390284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171548823) (lf 15033720928) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 8855211861385427648542) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 85221547048972) (lf 1827019) (lf 1827019)) (node (lf 1711438234930479164) (lf 8707908120375079010326) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 8191210140077751713934) (lf 1144030862041055299) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 91269867634726) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 8560172052492199690288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 7527136356769936703512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 8855355985369596788782) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 1153059509289091182) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11812323464) (lf 864776894858919964) (lf 11812323464) (lf 11812323464)) (node (lf 29140480991253) (lf 8264952078723155656732) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 7896161338824648720460) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 1107963581578215438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 1144008874291871788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 8855247890182446678046) (lf 499763) (lf 499763)) (node (lf 761933) (lf 1130494775867523092) (lf 761933) (lf 761933)) (node (lf 9445881521099197104318) (lf 8560172045895129923620) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1400995) (lf 6715317487938654404632) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 131955623329876) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 1044931880975925296) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9445795912016963928112) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 9445804923614265196600) (lf 1597573)) (node (lf 127005875364007) (lf 94568200896536) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 8264961094718503436332) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 6346391615862070296604) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 7822338320538517733428) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 747672310303211528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657349) (lf 783713201077731358) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1130480481410842632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 9445795896623801139220) (lf 17114783959) (lf 17114783959))) (node (node (lf 828746454143238280) (lf 954863187500105782) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 8265096195010743402526) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 1130531059885998102) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 792724799251415078) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 9445831951809099235396) (lf 4630683653)) (node (lf 59926672416811) (lf 7822194189957278826520) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 8855392013067104190508) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 1062958374113345606) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552966797) (lf 810737553325326360) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446959) (lf 116558702215196) (lf 62126769446959) (lf 62126769446959)) (node (lf 130855441318030) (lf 8265006136212335362102) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722499121) (lf 8707754990291166740488) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 30238650343447) (lf 1144001175226966046) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 117658348077086) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054145634328) (lf 1130534357481406472) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17248886969) (lf 8707691947592964833302) (lf 17248886969) (lf 17248886969))) (node (node (lf 846763051944411276) (lf 954875282128011340) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 17181712606) (lf 1071946881670430756) (lf 17181712606) (lf 17181712606)) (node (lf 3195149) (lf 1153012772662542374) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1153052355081388112) (lf 2617319431)) (node (lf 130303739125925) (lf 7527082313574408159256) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047094341) (lf 7527091332868290822190) (lf 7047094341) (lf 7047094341)) (node (lf 110016382146554406048989228) (lf 1130533264412213352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671480971) (lf 734173611149213724) (lf 10671480971) (lf 10671480971)) (node (lf 3691405331) (lf 6715398554930970476572) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 8855355995265201438784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 738668409583337486) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405158271937314840) (lf 7084333437505344225310) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 747687703466000420) (lf 2089087) (lf 2089087))) (node (node (lf 4362330137) (lf 1080981565829988419) (lf 4362330137) (lf 4362330137)) (node (lf 12953575607) (lf 112163071557696) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1062940781927301158) (lf 1892515) (lf 1892515)) (node (lf 3211553) (lf 8707755012281399296048) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8855301930079440338968) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 9371900848231422787630) (lf 15772246155) (lf 15772246155)) (node (lf 62129856897071) (lf 1153059509825962102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 8265105227498765598796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 738671708118220820) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410071) (lf 864786796906020910) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 7896026205547059920926) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 882786895388696596) (lf 15101305037) (lf 15101305037)) (node (lf 8658083937) (lf 8560181053094384680996) (lf 8658083937) (lf 8658083937))) (node (node (lf 10773348927598900822020) (lf 7895909108658213191704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8657575993) (lf 139653010145376) (lf 8657575993) (lf 8657575993)) (node (lf 16443580645) (lf 1130533260654116912) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 882806687403638840) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 8707755023276515573828) (lf 1597575)) (node (lf 1035927981061849222) (lf 105563317338136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 7822284272944942678060) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1130531062973005892) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971407) (lf 7526983236581629083676) (lf 131403384971407) (lf 131403384971407)) (node (lf 990904631520952460) (lf 9371864822732938641460) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 8707655911099364409352) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 864780749256523806) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 8265105201110486532124) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 792718755695558664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 738672807629848598) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640520) (lf 918839882200670272) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575925) (lf 8855401012569777553438) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 1130494776941264932) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 7231952430489609371686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 1153030364848586822) (lf 11074084997)) (node (lf 59926672416805) (lf 9371720692151699734552) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023044231) (lf 9371909854331165917228) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 1153030366660919366) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215988393071165446) (lf 864780748853870616) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369155863667154988) (lf 139648446742556) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6510223437) (lf 8265060179407863906358) (lf 6510223437) (lf 6510223437)) (node (lf 111225898279995991998988336) (lf 8707908112678497615880) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84023517438318590189256710) (lf 12080930868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 6420241643651337650206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 698139315498287116) (lf 778267) (lf 778267)) (node (lf 135256306679992) (lf 8707745990788493377558) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8117414155484147122316) (lf 1080976071694614604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 100067638165556) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 827427) (lf 1153011673150554139) (lf 827427) (lf 827427)) (node (lf 3260687) (lf 8560118009296671146032) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 9076861061328427384936) (lf 2617434119)) (node (lf 103915728511117) (lf 8855247886883911794712) (lf 103915728511117) (lf 103915728511117)) (node (lf 7046995977) (lf 7527136368864564609070) (lf 7046995977) (lf 7046995977)) (node (lf 132507057823949) (lf 1130538761970434152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722761) (lf 13087506460) (lf 9597722761) (lf 9597722761)) (node (lf 16308936883) (lf 7895990175650529263644) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 8855392024062220468288) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011597586608) (lf 9076590795872761413646) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 118208171532423) (lf 819749701120606252) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 8264925058224903012382) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956932425629850) (lf 882790748645785614) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093889002892771967038) (lf 7305703376888051138596) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 6509797401) (lf 1144037461594194016) (lf 6509797401) (lf 6509797401)) (node (lf 12819292335) (lf 131954281152576) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1153012772662198299) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1062946276331094064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10268778629) (lf 3277175) (lf 10268778629) (lf 10268778629)) (node (lf 26941189316623) (lf 8855355973274968883224) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 8855446057362144362542) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 5534689829625983565832) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 9371765730346996776988) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 9371954907919625748556) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 792714903646765076) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410071) (lf 1144009973803499566) (lf 3825410071) (lf 3825410071)) (node (lf 1548467) (lf 7527136360068471586846) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 85222083919892) (lf 14832738461) (lf 14832738461)) (node (lf 70927023611969) (lf 9076689887159191650340) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436549) (lf 86871619387416) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 7895990184446622285868) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1153018272033013808) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 9445615772429915291704) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p30929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c8dc518b88da12e289ec1e9227900a6014918a892f0c7c18e91a11f1500c631c8656805b3bdc07a81408053187c20e8daf1b5a00a4018802d1eda3bdc2fc84310866125c249844109ce45728e0c41d0bf2011c2188433092e009c267855ea37f0a5c87951bd8baa175c01351bb883a17d48dcc047093210c28dbc155033d46d638785e0a36716743b851b1904222028d7c1ed043d46b64428878a24b136489251ab850209fc8d4cf8709623b5a89ec6172279469e197821ea1cf064487351a587e60d528d1c2811ec1468628a8f1ea24b136c26f8f6d224a3bda8cfc23107351c360da81308e131c342e18708a33b07a430c82108d6b1ad41fa82bca33709fc1075199853243ca8cbc3e904bf16840e5425384be094c1cd51958a9e12728c9c5d90d39449e140820e8a3f1074893451d8a3a153428f519180ee18b420e844103da46440aa90b0a32336b4047518f8996146a047c597008207b428d855509a6132c06a8027085e08bc050808ea31b1b9c30185e0a10f106c843518b805e00ac765518980ce02021a2c62900d611021a1c343070e0d1209fc059038604fa01ac1e7006921f60f491848f7b1fa443e87bca30f004c0078164a30b184402f821082e707a407a8173063a08440a091838fd6219c3e343158e2e1c640b44311862a0dfc18851818aea45fe2c785b0a16301dc858517d829e166c28d517b823615f427b51798b2216d28bbc5c50e0e2154443887aa2eb16743448768a1770f9c85d416d8f0a1de45fb416982da006c0b450f98e3243e28b9c1eb008a08028b8c46d096945be07b8128a11f1e4c2db466f8aea16c2335c021014a423a2e4c66f0b9219aa8b6c24b22d722443fac8710fe945a6273855e839b0e0c1be85950399035e06b8026a2cf0f7c19e51658b8e172434e51638f2e16da8acd0a1004d4206840828e8fe745643f951618bfe225a8afc0f7025d45762cb855ea2b73f7c7f086a11fb9448e1bd912311114566446889aa29704548a551578aee445a248c3d90921454e2a19152a2ab16442d891538a8e12ca2dcc41b0aea15dc21a45b78b72150c2db51519146207e1bd8829103d453e194914d913a202e441880aa29715f483450bd87ca42f28a4c1a703791d963b2914787b21a728a2c5950b61450e26686ee90e7221c439514183de08ac013513f8ec61a7289ec31f042144ee1ec8406a273033c0775137803a178289ac29b0eca1a72899c04b09ed44c63ef887590ce21d2418c1ed0c4e17823d0c7ed0f4220c421c512f8c4e01a410e512d886e12d23ffc87d0ffd1fee44287faa25711942258d2a9b0f38341798d86a253223c41ec8831079449e02084328dd317843a386e90abd44960258432a247226440a5121878a0fea88fc3a50e9d44762a5855d093d07d60f381f4a237019403584b4a233060c26e8a82a22f16442d8403585e617a401a81f6a22b0d4c889c7e5110a2032095c0f7025544462d083e90edd42261f09088a21f0f743a2870f0f161db229cc3af0caa1d4a0e5c1a90395124611482c10555122e2458539092141e62b7864f20f144361ee876e9a27344c675877519d1344e3c187791a2504ce23987490b3a1a3c3b783890c8d04b60968013026510460f5803f0c0a0c1c102440f88220df4207510b809610ba884c2c12151441e1f38770a20b17e421651038bf618da880c5e903e943fe0f6821ca1f707b487d50fd83da18b410e50fb865a087a87cc3e30ed543de1a0851b05b6132c09850f58c42087a879c1ed0c420872878c57b094543be37f873ea1db0b6c19f50eb809604ba874c7db101d434e0d390d2a1cf03dc0b547718e8a1dc2872c867102108660f68218a1c7106c0f5804d004d4386265855ea1bf17fc24a842ca1bb17fc24a8434a1b715ec2af50d98fb6216a86bc607009a10c23edc8870fb51f8e07c839a8f471e8c3f150d5835a023a14ac29505220e6a869c55f070a06fa868c577219f11b424f50cd87020aaa865c02102dd4326315821ea18f07b411050c581fa0592861c0f702c943061de81baa17f11c40474125824a0454013411f8222047c01341bb8afa06ea85ec59f035203740e6482d834e20b285dc7450b3a1a6c3b750b983da18b411050b7876e103285ac57d023613f2859c36b1455218e43e8862a16318b410f50af911a1fca421c85310851e9e3d38840905b15fc1db81bc8fc320b442887e0a15b0ed484f506b8afe41aa3b5c7450ed5225e31e866890d721ac35f488b900a220c447486f84520a9a3d2c88b0ca21e9443686c090d7225c44c886a8f531ea44375099875a4262855d071111142a61da8406a14f0d9483650a586de0ca2851c0b5037942860f781f10735427e11482708f9722343e5509da1260fea401c88d100541de83b86c0a137194412550998ae619443a9509785b6425611483b90735424e83a8824a1230eec08c9068a11f06f40dc83bb025d42362b98750a11704840d05089835205340e550878c0610ca842c8850fc9420e451882787f61eb63d68826a1031d7c44f87f990e21fe23fbc8990fed41fe07b8026a0fb06a40e6507b899613da83cc6bf0ea641de4369075911a222a3e8c8990fa141ce45087d590a61f52838c899112d41be1bf833ea0db0ecc203506b834e02dc1de81bc8f571eac3e641bb834e046c0dd5069834e06ea833c4730965) (ReplayFast.packedGroup 6 0xfd4108820d00b63b5c2588f8701c6468a21cc18b1ecd0fd60bd8f8b1ece00b47ab80511f06187c20e805300d6110424b84ff0fde1f9441088851102203438483550eb20fd47c385131ec110ce02f8172844315ec27b417b80a210747c187271f1244947b3861f00a601ac22085151e3e05fc0168f5700be1cac7c6849709fe07a408586151f0e12c476b85131ec209fc1fa820b22260d52085c17f00be07a410887ef104221142d6853680a700b47ab8f6700a210747c18e8f00ae042c00780751e3e0c740bd8f8b0c2e141422e805302e63db47c48ef70bf213c4219417b821600740078e8f1f06014430f841d1b5e36b422e8f6d0bf210cc218857b02f6142c28787110abe11bc2f0417b80a21074085800f1f063a3c22e8f6d0bf210cc218857b0e4e3e243958f8d1ece01d478f817b005a3d5c18e8daf1b5a11b411084ad0b5e157c2738ef70622067417b8a5d0a52296a110c05703d23e1c30a82110fca221440683f706a9042e747802d1eae3d9c7c180510c3e10746d78dad0882063427f84970b2e042c7c480531f161454285871f08ba3db42fc81bd1dee0c440ce82f714a506f60258433086213b48f1410b9ece00b47ab80511f063a3c014818d00ae1c9c7c5913d00bb1f9444287af00f5014e02b91b0805b3d9c7c180510c3e10746d681ed00ee110427f802d043a087c18b871f1f16014c7c486e300ba3bdc188818705ee042c02091910101042e77b8f891eda136c27c911514b221dc0aa88211e3e1f0c085405d883a01dc2208597007a02040c781bc80a709dc7c180510c3e1cc42fb8f8d0c6e1a7c3468f870c261d64384867d10fe219c432402d80a23e0c30f807703da3d9c747818d005211747b6802d233212c42548f611dae014c03d87b30f5e214444288130f760174060827704420c5c8d2405d80a23e0c30f841d00ee11042cb81ed1b5e36b404180850c3100b60288f671d1e017435a86831f163e1c3098f890dc63e0c22e8f6d0bf2014403b818d0c3e107422084ff0e16220441087c90872132c28684331e3e012c02a802c88733e2c7c3861300a23e0c30f841d00ee110427f8f890dc61c2c43c8885101a11747b685f90b2e10e47c1805100ee06348df91a51ec11ad67c1805100ee187c20e84410a0f1c7c8e9405d9f0611747b685f900a201dc0148f67031a187c20e84410b2e07b46d78dad0e621c9c7c68f8b0a0e466425884a91ec23b5c029805d00f60c5c19087b304423c7c42882770d26143440088310abe1ad437b90df1f09141e7c187271f161cc47c6845d1eda17e40288f870a0e1a0e18b91d28c33470476545078eb2184c7c1805100ee187c20e844109fe1c2443f886710ca43cc31b82770d3e19f202ecf8300a201dc014818d23323d841fa805c887312e42a3846d086244cc88240098c2618e4385887b1102221c41088550f921714004814080bb01ec3d8835480a33e0c7ba841500ba01443418e8f00ce01a478f8f570c32141c7b3872f0e6a3e2c7c48503064a10e2289c6cb0c6d141e7ba805d0d063a3c0348f570c3207a40328ed700ce3c7c02884151f060c74289861b0c3a3e1c7c582890a0e1e82289c05d0d063a3c0348f5700ce3c7c18e8f750c3207a40328ed700a210547c184450a06144c7b68f610bf218dc3658f8705121e8221cc6e30e1610e443f468388a23dd2289c05d00d23d5c0338f1f23be3dd202ecf751f06017439b872f1f1a3e2c22884450a023a3c7b680410102064c1b18f1f0a3a16dc2d68cc513a20c9487a8f5680bb3dd420a8f831ece11442228e8f1eda17e428980e31dae017434186370c16188430d861d1eae3e1c7c581e90512140418f87a18f42084a341c6cb096d144e7c184451eda114474780411ece3d8428986210c3a3d5c7c5808100c60c7c89e817123b9144e7b084451eda106c7c185f908a23a3c02084331ece36b425d8f5700c618642898f8b0a020c7c89e87ef0fca20844428881101a1c2c3718f890e6213c47c68ef707ea061c1aa45139ece3e0c2228f6d0bf2106c2288e8f008210c42198f611b5a12ec7ab91df1e3e15ec39587270d06139c2288e8f031e03dc7b08f8d07ea36bc6d690bf062e05ac28991e388da157a85fc063233a1f94442880d03160d52341cf611ece3e341fa8f891dee13dc18882f70a9a16bc20785ad192512ee20d85f9008210cc218857b03da087410f80810c6e42fc25d86830e7a13dc3678555099e128c05080268d071cc437b85e10d06196436d44bb8676066a25bc4b70a9e12ea88ac5ef09c21bd2417c31f222a44f221cc867105e10e28f0c7fb05750af60f482bca3bf018c18e817f23aa47763f28885101a46922dac5930b69476e06a821c902b226440a837a8f63204443387b0a3b30f743c7840c821703d40ba84dd006e042a8cdc1e92335475e08c80b8a3ab0c748ce51d383da42c20dec41d03da087485883df0e3e0d0428d837f05b60b842a284cb0262009c04e81bca3a31ef406051b18c2e44f4371870b23621fba8e7c71f068513f60c7808089f313e42a284fca39b0ed413551cb807a02028e4c71f0a3942fe20d85f9086210cc0888027045e028406390bea38f106c2194181807a060477b51c58afa06e28e1c5550a9e145a15ec20f057a1fee3fd87e48f8b0e0415245bf910a1f122ddc5bf0b7646e618e8210a343)) (q (ReplayFast.packedGroup 6 0x1d1488645378836437228ac07321f514463109102820306ac080450d8e8e1bba119c1ef046513ae3a2876889cb1d143b644d78e8a1dba10dc1ed043506de0d381b68373069c0dc41bf834e06fa103c1eb040d08160f58204840707ac101442f883610ba21ac41b086911063a486468863107422042e783e20b9a216c42109ad08060f58200839306a40e441cf8352073a0e3c1a9038d0cee1d8908c84eb106c218421d883610b20dec073067500a62ce8028821718a408541818e8a4442079c0772171026620d90d6811f0e3c1c4833e8013051401340078e0e03cc00481710c32001c033818101010026004808f0132001c316810b0c32019c20e84410a2206f4004862f1b5a36bc272873e811f023c10e80f39ece1864003819300ce03ca137c19300ce1ed210ec0070a2214546d68619001236bc10e84e5013108761a480090c5e1cfa047c619000e019c20e84410c4a3e1c2e383451f1600247ab861108b63db4020843108da023c76b84b900b60a242c8859d01ea3d9c18f913d0fde1f94410888510be21a4406835507da14dc34f86a70c2503d603380bf83260202047c619000e019c20e84410b8e0104218846d0a3e15ec2eb8dad1b5e12bc2af80ff04e9001e78f808f1ece05dc0478f671e3e03d40308f750c32001c02c8ed70c5a08747b08069083a11042cb84b11f0e02fc13742758192009a137c0090d5618346d686191b5e09bc7b684e51f12179c286863084df116c004421d80d207b414b821c817f3c7c07a8061017e3dd20b9c26f070209d20a1c547097103d638380070c5a1864034841d088213fc78f80f502e63b5c0e181430f8e219c3df806903da087413b80c289cb010420e86030a3e10c427584e523c505ce30c8707000e18b4034813f83da476a07ac707017f1a0c003408f800e18640f6870700d218b410e841d00a636b4004845b1eda023c22040079e3e05e478f8f57000e186402f8707001218440f4881102e6065477b80f5017e3d8409f85bc895b017c0f484ad2306461209fc05f03d209fc09f9183041d02fe30c8173032a3bdc3ac80f500be1c1c4088619038604fc3e388670f7e039433580be8b7b3b5c2588f870d560a0410787ef1042217c43485378cf616f431841738e0e186403580f380120204020809988b63db2003c6191e3e3d5c02f870700d6107400486111ece0c7443e87e70fde1f943f588871042221443387b7108a20343e3817f08b60d541a98f6d05d2010440881730286050477b80f30006001c0ed81d30a6e1364217851f026211e42e78099004e02947654811883a186427f8505068a3e2a400c71f0a351fb606a80ec8f9b150c3e4c54709691f0e2ff91a08f770f7c84b47b5808202023d9c7cd06f6214c40e405380d2014a3d8c8210fdd1ebe0d880988f4311b4251475981c63b5a384c63d20cd1c1e7ba844f00111ad60348080867707b419d90c88cfb165c28d466b810a3b2a326c1ed065e18ac10d46398afe19aa029c1ed00a5186674784670011184e3cd8f8c89db13b48b4421183d208422f5c1e90c2246e20dec1ed0379143642e886710224692273c1e9224d125e2a088411106212a0dec32d21610616308919a80f7022c2af40538c56469a028c63f0abd00b631e866680531a6c88340099f06014401687370e6a3e340048f1f00ea00a474783f503263bdc04080411eda13e42db85ad223100a66d7802d1f061cbc028861f083a002478f80750e6e11747b685f90c6e45d422084ff0e6a3e247c586e300a6185c7c681e900523d8436586d11f0e3e1431c87590bd6255c8bb40299f0600b46d68daf00a2107430f80091e3e01d422e8f6d088214342cb85f9037a3bdc0c2802900a6015c27f87351f121cbc7c586e30c2e1cdc7c6807b0f6a1ecc410885111021fb4383919b0eb246a2004c02d1f061cd47c4872f1f161b8c029861700a2017c28283250e16220441087c9095a3bdc0048e8f001701ac1fa4009892e3d840168f830e5e3e2c02983250c2e017c39a8f890dc61414385888110421f24028861f08ba05f47b681410bf2002c31b86cb0da23e1c7c285eb001112b607a81750281125e029805f005a3e0c3978f8b0c2e07a419287351f121b8c282870b10fe219c3f58213235601421fac1952395087e3f785c5104221620bdc4af0abd042e20e80750a2a1102029cf57005a3e0c028861f0e6a3e2403b81ed043e0cbc20e84410b2e43ec78f80531d1e0d8c28d80810996010401e8f6d1dee136c0ba8a2280a700b47c180510c3e01dc0f6821f065e1074220859721f63c7c10e873706c60d8428d8f8d217605f42a28a2b143e16bc3bf8a26805b3e0c0bd85f71f1217d47c2802d1eae014c30b8f8b0e561d2c7c640539f0605ec2fb8f890bf23db426d84130bea3e142f18f67005a3d5c028861f083a014c0358441092e13fc0f4810b1f161b8c385887b10fe221c433885510561fac2e282110c9a0004213410b9f0605ec2fb8f890bf23db426d8f67005a3d5c028861f083a014c0358441092e13fc28a872b1e3e042c7c6417b805a3d5c0bd8f8b0c2e3d9c0288f830c3e1074029806b0882125c27f81e907ea1cc47c486e30e1621fc43387eb0422083402d8ed709623e1c1408f6108731b5431b43f5805a3d5c0bd8f8b0c2e3d9c0288f830c3e1074029806b0882125c0f48f8d0872) (ReplayFast.packedGroup 6 0x428442850a3902a1fc4125509b808a080a84bc81511121d3a846c5f90c6d3e463038f909f1f01247c7470d80861c32843c0490c0a0c24102505f808e10ba7bfc5e91efd414e303804d0869410e1eb90a6a0671ffc15d46458c8a08ca7c8c04d238d13c602584f089571f1c2a0417b895605ea273c61509cd3e3e2fd8f8d860a08127c5c2f50be207da7c4c61f0c6d3e1e16d83409f0b43a41a94ec38c420d7410d4e6b9cd63b0c23190529f0712042508bac9eff00cc11e81f4806f00dc17981f69efb017c18e82109ef718141024f7985b60f7c1a04f758a86146a7b4c0b109413d460a481009e4300fc0348f689cdb17ec1014e6ba0a63dd47a88f2100ce118482f80411cda39ac2fc80bf238e15ec2368f77103611248214f77899645727bacf21008204d48298f7520be17e48e384492086219c33ec4cb0cf93dd623090529edf15ec3d04f219e4240ca7b6c54d0b613dae0fb90e906ad3da631085fb235e43fc10287bb04053d9e30382049ecb0ed42038f61871209c27acd1510eb53d5e30382029eab165c8c54f2188aa414a78fc34906860c745e74f1d82320eec404c57f20d1129e4048328894312842a384a6827f18b409f4ef78cc61b6276cd0cf08da150c2594ed78546210276ac35f080d3b361eb84089d9709343fa87689d1f0b6c1854daf8c5643fa6d6c2310bc1221e2a68555097122162a9855d096900b62fa802c9073174433348218c8a022411947c18d8a17222f5c3db0819131e39b85b6897715d488b44ad87024522249c05f0bd50af619285050959030e2ba84f4818315dc24e40bf808217e413a408584fe030202cc2bd000e021402c84ba810b02fc02086b480b30af400380851b5a208405f80410bf209d423c8885110e124c07687c30892070c02c80071eaa16ac7bc827f0d6e030c26387c11071221e0038887104136b605f804110e301ac0404869a10a082a429c3e1038d190e16e8100857b001c05f8007057a12ee25d84491da912ee035881b10d1124e2248f5e857b124c42981950c8600ec00388210bf209d443887c3096e45c430d85130aa612ec15e487b85c20402429c4930c8600ec0428007033620842fc91c704ea15ec429873509ed124e321803b010a001c035834510362184218887d0b8e09d424984b90b2221ec0e184611f2216ac2828b9c903315fc0dc46438c8602fc003466b8a9e16c214cc2990cd502fe40c806b103602fa25dc069097536a613a842f0c0613da44cc595039122362ff87a089e313c4843486780d6206a321c89900d201ac00e804110ce17e48e382750af6106c003888d096e186c31b86c30946155432185e10dee13dc0ca82bd10e1223644c806b111a219a44cc0ed10ce206c446c5f9110f144c25b488588923c72433c00710ce01ac4104867800e21a400388671041220e23890d490ff36a46d5855e90cf0104042800708620d1440e88610b8e471c13a846d0972167c2c8887f10ce0d8c43d81c311060c942308f9091072ddc2948b7890ff066c278873e90fb167c0e4487b88c23c8243cc6c30c6d0216042801300ce20a403f8084817f118422a8f6e810b02140338007017e206c040819310e311247b2418580b60612430c625086102fe0428067000e02fc430486988c23b62433c4611eb1219602d827f0f7b083c3de80c290c311847b4485fa0de102242cc7430dce1d0242bc5ff04e9215607b882890a715342aa84b48c1711d401342bd9032208422485f91ebe3d5476a8f7907e609fc02d86b7057a182c30a86170c6e3dec7bf86c90e4e3e043a58f7c90a30274013484f8f2e103a426c89b20ea4262425c59520f921263c485b6908b15e40dc40c181821ef4107408580ce001c040818f010a03b442281ed103a12dc31391af028e20643e6841b004e028423a8275085e12d4301854d09ed21160038845096e1f2440c85ab1042112430d85f91ebe3d5476a863704fe1a345de4845800e10c440d860b0c4a11844224847a22e16440a148459ec63b647ac8f8f07e609fc02d86ad057902160338085103a12dc14c88418c4e43fa042c06701ca001c04284b71042144c2fc881988aa11247b54085886e10c440d860b0c4a0214109c461000d021676c8f591d9a20647c7805b010a0a248e88212906f1e5420748358b3e0fa483e482f94ea28440e989f8905727ec0f08a769053059c0b583e10b3e41f2410c46108923dda40ec62d0861206e30f843090333d647bb831f02163e423e4d1170b221f2240bc057105d204e1d7909a8a27186c28945bb80be16ea408c41b2319018e03191d4900f1b3489a480583ce44023f7c57f214507e60f381f883ef079c0fb41b3834606ca213c413084d07160d281c4842707a4109420b83d2082a107c1e9041d08360f4820c8f9f20a43e7476f90a61dba3f2c853106d1f0641087c08e0f214438347c790e220d23dfc88310091db6446876c8eb322343ac463b913218ea3cec8990f391ede44c88068f6b219c43f479f910e1eda006c885001918ee430863a8b8b215c2e24541909a15023cec8470a811dbe42785408edb21242a0437b90320dea3b4c81b06f51d6640b837a801b1e7400647078f3e0032377c5d90cd11a9e0d391c48d0715e48a2467b80c646721a2c41d068919ae0f6912e8c8f1d1c8a146198e8a45d2309c41b2215179e1ec91088b7b))) (q (q (ReplayFast.packedGroup 6 0x12ca47ec63d106116a62d48def08c237aa2d4cd4708fe15740d5854b035a252447e8027083637946f5849f0902176c2fa85a90d9e199a2d4cdeb0aa6152c6ff85af0b5226f247ec9491a2a11fc2fa8383034e154c1c5854b035218dc3678dff0b5e37ac2d488fd081a24be49781d3135534560d581ad237925962e8866c929334546f289651a2a379401e8d7109ba15642a584f51a8e37ac88e848117c5121618f8bbe88ff252423f84851a2a379268fc6a10c6134560208d1f08c637aa242c47f1a8e37d44a484850486368401f896588ba347a242c54b0aba108c252847f1a8e37d41c1839504e2121223fc47f12924a7c699803f07060e541388d151c4235544b28f831c8d4a7e23f89491a2a388422c8e469a2b010469984631c8d11fe1c1839504e2252494f80f108fe09040d38041007a34546bc8d3f83622aaa68ac54b0aba01042528241090911fe2ae854b1a2a010401f803d094a259423f8d3f1a96152c2ac84f509ba30a2950c4b101d54a7e03c80f0a537193c60752998d6e001a3fdc6f9061d12162428bac841f0a0430a805705761fec107496592ca4a6c6aa4965847a09046d9494987060e54138855d0356152c0d689491bea351c94c8da10486259495084a492cb368412181ab035a259424292a11bc94a661c1839504e206ac0d6929e92934a641c1839504e215742a584a3035606b44a48241254535062e78274929306ac0d689491a8208fc951c96508fe4a8620d8939004d25260d581ad03d6438c013847f12914a7e10181eb0b9a009a4b2c1ab035a258c4b2802688ff4a7c241847f1a954a7e6a784851c314a661c1839504e206ac0d68d552532009c0f58db3047a24e294cc383072a09c46aa855d0a96106c2528e21253236cc11e89650902391a94ec7db10b618c294dc23f1a814a662e68202a52f196432f85e0a52b17fc2fe84f2a52707bc0f682a4a52305640af8026a51f16140d185670ed94a361f0859b02c2072a945c3e1029a071a944c59b029e0722943c59b029e072a1b8c3e102ba071a127c60309e2471c05a81be8493093c1b88248a50b16142c38b889d83116422b8ec0a05f40a47598465205d4a0e067843d096d4a061dd8091217147ae3c191eaa4ff0ad433c8feaa4fb1c641f1859d09c949ee08c8310a4f3150c2a3920aa4d30e841599268a4ef165c21e84bca4eb0f9c156c7170b321392154c2ad07120aa2939c5970292146a938c11b0d4d48fe1dd923ea4df035434682c7055549b63c387170c3149ae38b8028a4d308941255267812203a28f5d1eb0ea5499609a80bb0389498e08d84f4a4c31dcc8bc525f8af2424292ec0af0371496e3bc91e4a4b30f6415352578b1e16ca92ac62b0435494e2698100a4370dac90d50738b1a0f543829072a4a30ecc1b2840aa49f0ad41128653012e092a926d1d3096d492e085881d067d492633c924787aa16343af524585d62052921c47521a949061ec82c5080d48fe08c81b6a47b193c435c4c310d548ee3008202a42f0f6490b5239875a440437987cf112a484a8c9c5d3232548de2b78752a46b15e488b5233844a428a8c1c2b5230548c63758768a45f0ecc2055073827a1d8483981c4a45b20543f88246a4570d9c20552298b3a16f2913c3b7225d0bbe17781b2a44b0b3c20752238af245e2910c2cf106d487e3c590baa43b040c0db521b876e102a90cc0af1059485e16290a6a42b089415a824aa42719542b787548a7315bc29c521188da1272907c2d50de6222a906c7870d1643e2905c68d01aa12e2904c5790b6b1e242da51f188ea47c2330c21522cd196e330865b0bc1481e1e4875c9dab0f5c76a484f86d6213a8aec3dd076a0b248ae51758f2a45d2902c3ab0de61d42901c67920f1476616591d8a4030ef405681b7021a045c86b854700fa009c8a091b101c643528ffc6890db547f62bb85b0a3e702a48f951fb84520b0c06a869b07ce0aaa8fcc7730b6d47de06a8846a3eb19e43af51f3813e009a8f8c0c921a947be2a784a2a3db17fc8e351eb8ede224a8f4d09d0ea1479e32791e587f6424c3a951df8fca121a8a6d14d0eb9477609084f68f1b1e342db51db8c9e121a8eac3bd2341222e1d5888b0ea147463018274a3830ef48e051cb899e04028e2c215019a0a928e0c57921ad46fe1b58406a36302b40db91b104e146e683b874ca36309ac08b91ab8c0208128d4c6490ea5469e08c830ea2170ed4160910aa34b132c28c51a3887617828d0c0ad036d46763ca919986d6103a8c8c2c9081d46363ba875ea30b048418751838cf221aa8bbc663016209c28bac367081d124606a8490a2d30f748aec78b0819450e03a90c290d721ac3af51358b2a4222899d16b048d444638282d5222144be1eb8361081543ee1f290fa9117222c17e5127871e09b2892c4cb09e544661c4826ca22b049c834484390861d82888d1510ec14436162910b87b21032884c3d90555441e382875ca20b0b5440a44ab8956121a880c3a70ad2025c08481b2a1f7034442550f58aea16ca874d0ab0eb9437e06882aaa1bb188410d4843908622823f2c7e51125435e0569148a19309ac85fc22d0ccd41b61eb835920d942e62bc9148a1630f5c1af840aa0ff17ec01f82029f0b3e2c17a8f848ff301b483f476981f20b9a147c28f0ff21da276bc06f1dad1c36021870d0262) (ReplayFast.packedGroup 6 0x16447104639802218e2127c603049d34ce1e991f4911b11b444649499a6625228cdc4d324e545de2659262a26f0eec8d35127859a45da88ac05b233539662c68e589cab0f3c72a4e258b223892275c59d09d5441e2bb87a0a1fb15ac902508d8c3e4232871c3af2425435e1de90d6a06715f488a47ef834e1fba7abc3b70375391e2cf8e469a671074699481d809a3d5a03bc07710393e0e1ed92869daf02643e1826a9ccf41a48a48087024939661ea875c9cab162488345938b260f8c272424f843a15fc1274e4787ca03740e74e438c52142c218488d911a127a71fc0ad247d38de05792709c671c641a04e2f8d16214e3c3818082c305844294e258aee16ba191d0710ebe1d6c29f83231029388625c85470b5d38761dd81ba9c33034c0744e1585921032701c59f1beb034c83e4def8b420fa42724deb8dfe47726f2c14d07c20cf26ebc6890301374e1dc9127061913ae34a871509d5372638b84ea89db012c27691ec9ac315fc8a44d5f8d1e1782696c3e70d161daa694c715236934961f485a10302139434291b48a830dcc2a0497b90ce165c2fc851f017e15ec26591e2929317e413a8077238e206c49dc57b08da3dda480c06701ee063c0b5487983a6335203cc87901de01e443c890100e234a42248d2c920301e443c893b0aa6152c69685b10b56240422a8d24920306ac0d6841b008e253c013487992020afc43c806b110921e64a483950356154c1c5854b035a04fc3e185b11ac210746998027054a21e422a8de51abe37242d5827f12f521e61c58395054a069c0d4887912f624540ea88e49ac3358471784551c29358622284491c31345605886669293003c01d813e90f335846f54559807217cc0fa4079857e01e42fa88791292345403c82bf0aba0e542a9838b083a34cc6e9813f00e20a942ac84b89ba70afc3e18f828ab3007430f841d0bea15626e7c07101d5156631e86c30d3a15642f04db3803e44da2acc55307160e442ac870f09ca1cc42864d9d83c2076c4f24d8583aa27c201bc5f3006d3456007813f008e3e0a03cc079057e36143e18d151b0a0afc3e18e1d08b2390a6c2cd851b3a114c2268e429b3b38cc2328e2e9ac3373c13f8d609b0b04fc038807901cd359e1ae836902d1099e0228266889701342254d5581aa03a26a0c155033534fe3688621121d24060328d3e84cf1804133820291e323c40e981db120123c647881d5135934fe06f80e3027d13ee01f844a89c31b442fa8f8888af1744334444b84ba48ea15fce470aba154c27d84b509c2115c6aa844b008e106c27d8d67072a06ac1c581ad1a6601ac6eb80271a7e37d415282be9a7f115c6aa80e509c134ce0d581ad03da01dc013444b889638842a5855d093a115c6aa8d3f08b234ca69fc3950706069c0d6803b01ca09b405c44fb88ae355406f84e08897138427d84571aaa01140358e370896110c72a8e211cda02c405f44fb88ae355402281eb035606b48718027083a38842218e3688af115c270c4631a65115e22b8d670122367223fc03f04e5115e2ae854b0122128c2318d330aa602ec25a8d3f1c421204035847f083a12e40d58383072215640d68d41004e00f401f8d851b66115c72a85130bee399c18984fb05f2138464b4d418b9e144c22b8e549a7f01ac0208d411a7d36de039832d0431367603280e308fd35fe0e98ab49af707545bf4d7997ba356655d8d4f83a62ce26a6c57307621d4a6a5c8bf03a2247a68cc07721f924ee09f893b019e34626a2c28123c2139a5dbc5f510f3186c43c49a1863a2eda49dc0bb01cd243e2fa8636810b016c04242bf84fe24f209fc2bf027e3b5c07648f59efe40cc3ee413f857e0e541c5813f1291231e20e84b28b530d8c0aa8dee857f03c41ca838b12760afc1538949083a06ac0d685a9127a009a2d4c1a7035201fc5968aad03a2286215fc0ed08fe16a4078890f118e0e0c1ca826b134223d415f493b81da26841c18395118e09ac48780f10b5211fc6a588f50b5203c448788c707060e541358d450aba152c6a782811b3a08f449d849f1a9a37226a7c55d0a9636dc11e893b093e38946a6c4811759352e15f8d451a9636741408db69a9708f449d8d4b1ba6115c6e44d4b8502389422b8e589a8b35141408d58857f15742a9854b0ab212c46a6887f1c6608f47bf86bb0fba1ffc15f845707f2385471f8d3f0d8a25aa49dc041127534fe0d581ad0836010401349a18892243a493c8dd03a2242a47ac47f0c7a0e0c1ca88c704d617d48de48df8bba19b2463c90f035a06ac871855d0a96127c0f580f1007e009c46385a908fe237c2218d4a91bf06b40d581eb007e009c8718601088600fc0d388f5040a0c146bc81b111bd23d61c1838b080e380c1f98944918f10740788383034e0e2c0d48d4d1c2a120447a8927036207440e98d7b118e26840ca8406921f03c423f81ab034e0e2c0d681a91a7e07ac300803f004e081446f890f03a2074c45790a7128934fe6a780f10b520e541c1826b000e08f469f893b835606b449c893b004d34fe0d3803d1a7e35fa3cfc2f51751026e3cf809aa53f17d431e91bd8d8619a209fd0fd027e0aaa7c1c45d08c638626f7c71f0681017602b805d09cd35c62fa88390c6d351e6118ac703aa2d1268acd1508be119470c4d159a5a115c69249bd8bb219b24a4c55d0aa6)) (q (ReplayFast.packedGroup 6 0x4cb62be9148a18f01cc86342e785ce0e6a963d351258d4c465e88bc706962f72873c0b3066f045c0db433187d24c44156816a85cf0cdc17342539bde0edc99683e90b42072c1989327106a06040d3874505ce0e6c0468253036e0ab487346eb8326072a173c0fd0dd60b9a9c8c1a3034a2a929c7c5fd0e0102d62bf81170169420e8418e54a71b0e941a590fd2717424c89053618dfe461295cc13d26d5225e3ba9361112e405284bc3bd25711d861e7876084730e9c11c82f505d6425a9b6c3d726d90bf61cf82fc843f012413540b5816a06e20f4c1e9043e08329c4c3a50ea54e163889384a70f1c4438d865aa70b1c6c94b533181ae4cc401346e98c521ba29c1c3cd07aa33329c0c225074e1d622f5c3b70bd51d561d5875480230044010812ea6ff41d43a792bfa15e1d641788246912f225c31e937a988308941d790af0eb20bac97248839106193c95f488391063102949c26b0c7a180433351058e321dc2445c3cb22091bb637684d305cd0bee16a82fa8287150c0a140dd87ca037494941078de615ac083888a8ec316243b0537d87561c729b6c36108110de61bc82d326d946fe1ed91bea6f7171c34e413b82764daa9bcc2e106814dde1e183c919994dd62c58d0ea60f0f8c98353738c3e17829b8c37f06814ce699c8c59079e32029b7c78b09c9217e1eb878b0e32217a14fc7872621023614f808ca2230f2c33c858922214db619f820905194dae1e78705229e39529b4c26b0c024d8a9b3c21505494d9619982a48c8f1bdc32342918522023a9b1c03f04094d863ba8679202d4d7e38f815525d919f60aa867ca55f1884957535d8df61d0a9adc61d0e453d9e0268f669ef71bec2f0404584e209b40228f7aa6b30114021830a8d2f0e8412346918d221a5a9abc3a104954d561dd930aa6a7080c01f830aa617046484d923e8fcb122c3f2853899fb4c2c5ee48838caa33f2052c22f014a220a11dc23b0e9d4d4609d81371739493692682a8a56b010c95a534f93561de44ef534d845e490a9a5c1ef03da0a9a35ec7a90d7918168b5874e84070c2c3028202a69345ac12647618e0a1d8210bc2db0dfa1be410b519f8e92467a997c6930d3217820aec15d02ae009a98ed0e100e60a92954c74725514ade02180450621438699782aa8c8b15ec870408d811a19123f7c597263918e681983bb034e15fc78e87ef0c724adc8de51a3897212dc23991a2824f1bfc2be8126a137181484d830a8c0b0c2c302830ea607167c98153478776048c1888045036d478616d91e0a68b0c341cd81f30446091a093c12720f54d0e186860125810c8e1e987f706454d060368164a6670f74999533f8796205299ec57b09394cee37e86f90d014ce61e583d3199942262cf9088a66f0f7496f533587a20f4c5d14dafa65236bc1a053338f1e4b7a998c14b10f94cbe34c91af054919860a886609ba70ee40fd8dd2a65b0f6c20552c389a21c4437c92c28883196c22085e0a6571a6c157532985b60cf2993c1cb00da41f2992c3b9024602cc0db532391124c868388e54a63f150c2a384bca63b11b425e4de58632379298dc59709654c661c7826a9eb3226c72a4d5f8b3a13ac6af84d69bcb0f2c18f82851eb118ae0a68de5068218ac87f806f038d4c5e16d8719067d4c56033816a9ba700ec13541fd83fa374a313c2ab054a189c989c069235d4c4638c8deea61f162469952138afa484a982c68925c11c862cb83e30e424c1292ac57f0f41086692a80f3043201cc28e530185b64ba43dd874726014c363c189daa617289c1a78bd0a26344c437a530985ba03dc18553078e421dc2982c6890ee14c0e1c382dd01ae41f2980c2db0f760f7c3a48216a5ff165c03b52fd8dfe048418852fb8cc605ca692c1810cfe349297cc23108814bde1c48272a5bf1a2496f52f58b3a462a979d1d30a394bc6212848aa5df07c495d4e47829e391a8d4d075235147be2a191eea5db0d0c68c91c8a5d71d24116839aa5d30ee40fe86fd06190c8e191828ca5cf0e1c1be830e8013052c00452e58ca2089412352b9816e4ae2971c1fd0dfa0c42970c78721f1036e0a291ca81af036c06b52df8b3a135a96ec4cb22f546ce33891b2a12b06ac16e9094a5b73edc7a6831d201d4b660f9830aa5af168484452d58b02157a969c1130246009a968c81d09f14b3e1e283c716bd4b3631392cb80e643fa964c38f07020e546d652c7951204f450852c5821e009a09cca69198a04e45bc52c385be1432960c30d061e2776024820293b7276c4ee85e0a57f194461652bd8ade15cc588444188e6110295dc2dd004d1cee37e873aa57315fc0df52b78226009a95ac04506254ace15392af055536b68508dad07354ac61e383c316f139b60228e6ca5570f1495552af80de46ba956c7871bad4aae1e18c58a5530b7c1cd52a784b60c4a389c7130625231e1cd90a1045a178220fc41f118d4a96010816aa54701a410c5273a11a3fa2931c1fb02e50bfe17f839aa46f16841f48770a427049c0df5205860a05ca34bc6970bc1399e2be8e66a4031a2436b51f58e3200a28f0c3e1073547763fa9268a0670eec819471d8c9e48da343c12109f1085e2f08687042e0cfa389c38f04e50c0618082728d0f1c4c38e85e08d031a0434385e0a37b0eec83451b58b2e12e28c1c3d32305469e71f92009c43) (ReplayFast.packedGroup 6 0x13e20f804f256d489e1ae9316879b0f3491340db8222036a95ec5652579036606c934ca5f31a4c97c52b5872a01e4324838304e1492e0178006a3d70e948f551b1877a46c278fc1351e3d475e03a924a883f107c02791d6883f1e54027841f01a6361220fd3ef0d9a107c3ca804f0e6603a46c2859f27da380c25c838706fa11d495a80b8a74714d42978a70a6770f3c62a441f883e0b349d0804f083e475e16687951b0a22be06980ee83fb17dc0fe441f883e1b3402780f101de034c06780c90bb6029c3ca85db115e475c99d93bc8bb74e8c4ff81df1529107e2ed82cf009e4ee406980cf019203846c283bb036e45242a1841f25a6475e8eb890aa773176c07482cf009e4ee49f693c6a77303a49dc92b7a0664ada9f9c5290a5e076c5ca53b99b0a167c70184b9070e0df423a93b8a7e314a45ed53c587920f141e18c5c8bb703bc06480cf01e2176c20e93ef0776029c05793bd25de1cc436c93c521354fbe3ca80ef01a6013c6c253ed8b3e034c8c552b78a6a14bc51145db81e212dc06480cf01a61e5402792b7278e454c46f8d85237a4b4c2e685db0cd94ade3ca80f1096e032406780d3009e1b6439892b7278f02bc6c252b7a56e02e445793bca78b237c96993b8a76f10740f693c6a74707540ec89e6a5a30ebc3a851d783b64e8a0ffc4b908ea02e2027c36927a207fc027496582421bfc96892fc91b7168c46d460b86fa0d02027c04f0d9a03ba027d1d7009e038491f81ff81a61e546ce404fa3ae0b343ca814321224edc0a188871bd6424425b836927da23c48da8475278a013c05c860b1c324ed2027d2c3002a25942cb84b7083a005402781ff23454fb60a1909127da42246ce53ed8286424425b836901d206840cf811d021e01d405c816f08ea167c25c53b7a316167c6ce53b5a76a4eda8ebd1d70f2a03bc0698f1d1b394fae08e81fb06154fa60fd804ea3af475c71f879501de034c6ce51d786d203c40778087034204748eb52fd86d24bf24e3c019001e02e24b2c4b7083a0da42cb92c311e2468c30586fd256d248e294852f138d23c6087896491b723c449181e111b5182e20e91b5087a182a9f3c3eb07354f962a8855b09714f8e2cb8518897b153425e53e180ea10c2316c62d0bc14f7e0238274a7bb46d421841bd837a145a4a5c52f12951c4e389842e888317841168440a7b71d4c83a83c927b320941fd53d78b8e10c29eac5550a8e13da9e9c38706fa0c329e8c11903414f3e0f593cea42715442ad84b2a2770ecc89d51e18776484a4a2c1a923c122be45781e312894f3e0f7826ca79b042c39f53cb9f2212829c2c41d0c524e1421853c98c9201e24b2c4d312c94f1e3169296a78b026410e86130c060c429dfc5f70bf60c328a6d3bf085d0cae1e7914d06554f0e9e18a710a56336a9e1c5312783148c5394713809a1c4a9dfc3bb0246011c0db49bd8b9626f29dec3bb25de0c3c18681eb25a54eee13a80150bc14ee69ac80b8815702ac0134f5187a22ee246fc5cf11bd259616e8f50860f171c4b24305860a0c1a463c3b9118d36766ce81db03c22a529dbc91f03aa23b29dac1db03c2235a9d9c93d056624e29d8c37d0ee14ebe01d80eca75b01fc05c80ec9b3b367459852c580864b126bdd3ad1af62c029d6c1db03c22a7a6cec1d5156536166ce8d851b3a28240ef8a9c9b3b078c6ce4d8583b236129d5c01501714ea62ff821ca73f00f4962808086074e7c598404f823a013a17fc30305fd1c4e1dc804700961c4a9d3c4310ba610b209fc0710c5204fc9d38430a74b0b749d253a78a1605ea9d2c10f02014ca6036806f26510c1e04c830709f14aee85092bb073535860578d60a747076445f53a1815a03c29cfcb2d05662caa25ec55509794a9600c92a4a73b15f486b533981a64a22913c58b027a07127bdc6f71ef5463623680b121e1385690a87f31a6531061e2858d0efa0ae41cf82251a66226c45190af27021eb434b82eb07f51ae61f08e028b7b0f241e38ba286bf034c41a432986fa1392147cbc706be0f745fa8c41051e486485b82c90b92220c1ee83b7081637d42ce84e5055a486c397816902723d3c7a986b91e910a3e1af83dd1c2a0d7c85d859d0b7a37d41ee8c4117ea1394381867127320dac20782b127222ce455d8bd117662ef416a83cb044a0ca41474e15876a3852620d27d06bf0d7c5e346bd8d7a227a1afcbf706be0edc8c6922717ea0d7c1db8df5221a4ce462053958eea34ca620cb3917a22ecc5de81a518814e4e16490b6a44f489c1af518d815a0b240db90b7071209ac858c271009246aa1afcbc715760d7c6fa919927290d7e5fb8df506be0b241628bf526724e4459c8bb3177a2f44620c58d0cf20b549c0889b23190d7e5e38df527220d7c1a493932162103c1da82b1058a2fd45fb8b3917662ef41ea858d18821dd444d8d32a737047c0d05399a72a2aea9cbcb4d03a228ea9cacb3903a2289a1afc35f112f0d84207435f97ee0b24162939306be225c5fa53939576289c6fa81d11671225e5d98bbd0ca2225a1bdc653012e0922194c3a90ae6194440a922d11120bd43aa428f856a08941d481a507960b541bd828f1016070c194425384a617aa9a8cd3321561c726fac59f07b637d2963d0ab0ea50cd616a9380842b054410a8342852b0cd414a4139a58e04e28bbc57d22ed)))) (q (q (q (ReplayFast.packedGroup 6 0x253a031c94b262101861ab861d0c6e01ac04088672672143c28587170e3e107439787270e5613e45f192dd09e62594088920b0a92152c030851301c6050a030c0ed081e03241df83eb22b1000e1ab861d0c6e1d2c397872b238e09d42bd800300c20504031806b0f421b449c28023081e37020a0c6632319018e3958727208e0d5c30e863704ea471c20d874b20fe050417a85f11da200cc2bd84d91f161f7c43a86f50dc2018c97e8081003a36cc94b846f0945018e49f8ba9252e090c822406180060d5c13a872b00c601840a0406386ae09d4058800306ae09d424c874b0e5e1cac07280a1081e16fc6e08063208937061ab8275238e15ec20d872700d6219c040871f20f6047c4b28bd59282250c1a5893e8b7f3f6c6ff8e0112f505066e18dc112f63e02001c35704ea1d2c397872b000611240a08061000d050624c905501ca02c47f1840f00c708fc1f98baa80c302c483f40038892000c1ab8275238e15ec20d861d0c6e1cbc393872b00ce020471b818f1da62f34789822127aa06c426684a3252e198c4b288e880071d2c397861d0e563d340bf850300060c5c98992da80071cac393872f06ae2f347a690590e9601847288e5306a6203c40687db210a16fc03181411f6e000c7908f8b000d2f361748205175d1d2e397872b1c2638443a58bcd1d5225ec8028449201d2f36231900e9793096c40e4497892e14223a5c72f0e563a9a359d001088a3fda1abc35717aa2f242fc87270e56178c3598bcd0e96409a5e6c6b3088a1d2c81e45e38b5e115422490208b5f40a4222903e86af2f542138bc906ae17e42fa85fb0e5e1c9c30e872b0216219c38f8717262616bc22a800700722f342f192db1e9a41640bf8f848bc7178c3a58f4b063a3ed25e6c72b0e5e17d42fc835717922f54085842710ce1c7c38b861d262616bc22a8727245e40322d7ce891d3216bc18e8ff70d663ffa2d7c5e3205213142608bd10b5e2f3274ccfab0d663e92744cf410d663cf25eac42717920d5c2fc85f50e5e187474c8ea51ff63a2408588671e7e1c7c38b931317aa178a752c5f508aa111481d8e99084e2f241ab85f50e5e187408588670e3e1c5c98985e320123ec418e8f489d3317e42fa872b1d2340d422a90549d13407c224902497ab0c747d445e397961df45ea45c38dea170c7be4559898a13045f3442797920d5c2fc85f50bf6178c39787270e56109c2ac8ea51d8a3ac43ba8783088a2f8475b871902162f2c8e98e89063a3a622acc45d27de40d47b89031031a1e0c01790191ed5109e213845108ba4fbc0c68559204240dc7b9810b005e3d047c28317063a474c7d545598c9e1562213c6510c9e3a4421385598f021e0c5eb8e2517b9109e7648eb309b6156401c842683f300e40fc4f9387d2072a5f9c89b20ea35325e4cf9317921c9c39785fb0c6a17e41ab8bf2a007074c5cf4bf3a7a62f7c8288bf30e3e2f4c801927b157a4a1c832c1d316754146292852917ea4f7497e8beea0070d3c5144f938e4e1cbc39585f91d4e400c8324ea79ffe11548074bc98c6a2f247c98ea6a0334f1c17a8f730e963dc2801c72f0bea17e43a58ffd9ff611548044f938e4e17e4395872f0c6a17d41ab8bdf1ffa3e4c5e9834b20061e148ca8bf49f2718d41ab8bdf0e561c9c39785f50bf21c7c38c8bf90ef23e4c17a90039ffe405422a922e9f2717e42fa85fb1ee64ee47c9845d10ce3a427fec63506ae2f7c2fc872709f21c0c7fe834b06a22f4c514871f0e32046c5f98bf9157a16243bc833b2156481a7fec5f90e5e1c9c8324ea78e4e1cbc31a85f906ae41445ef8bef0de6400c5e9834b1ffa111422e8ea6a0071c7c2928bf29d4f1cac393872f0c6a0d5c80c90031d4e1e1443387171c4a344a9f7d3c71ff94146393872f0c6a17e41ab905117dd4f1e7ff874b1ff548be3a5900ea0cb3ff422a900ca0a31bcc5ef8be9084a3ff4292834b17e61c7c5e94e919d261d2c7484be5876e4cb25f1c5550a8e13ca5e1d05109b640925d8ca7f147a025c4fd4a8f950a14bc5474baf800e416417a900e8fc301a487f440b8a0e01da1abc5f90bea18d42fd872f0e4e1cac2058e250e561c9c39785fb0c6a17d42fc840b07da1f845e183570ca22f9429783ed06ae19445f28be3175e14a42bd912517612f965d98be381620b240b94bc38f022f0c174828e97871dd43c08be48fc31cac393872f0bf618d42fa85f908162f0c5fa44278fc2109a5e1c52f0a522fbc9e38bf2881716dc2058bc317de2fd429a852914522fcc7ab8f83157a075459d4bc39786102c5f14be597ee2f1c1ee922e97c7193c1f683570eea1e045fb8bed0e2e2fc42968a2725fa0a3a1abd065202a3e4c81a82f5007211147c590450fbe042c8728f5302fe0d5a5e1c40b17ce2f8c29a852914422f947ab8f83156a0754599440ba7ea1bcc9f7840b17854fbe9fc842527de14bc2928bf70e2e2fc29fad3f527ee4fe62978bf4a7ef193c2129030a7eb14bc5f353ef8c9e1dd481a440b87664f4c20553dd94522fbc296857509e6132c5f951958aea4f722d7c577232a16ba9eec4f30b6715342d953c78af644929dccf81088a3dca9a6c3d706c2101a028d2950cce1d24028413b85aa04ea8c2c2db06b6461298bc2b907f54ade1a583faa2a308948a88d3280df01bc87941c587aa071220fd3dd096d) (ReplayFast.packedGroup 6 0x1c043a1401f8712101a00bc41d002e2524222845b08aa40e200bc41b101e17542e6801f002e020431b8171211e108421cc2cf2339106e2f189230892230c4a4841b083a1cdc359843907e63f32491c41b118610742f1894908723f2c39b83f31fe9230e461845508b611142f1841d207210e62ea85cd0871230e2228455083a230c1f98fd49187115422d84450bc6107481c87372001178e491845b083a111422a90390836178c46183f72001248e20e841b0bc6252446183f71245230e00b801f101e107420d80f507ea1cd4397851d09f216dc4614949883a106c4a4901d08c2406a4a4c44f0892408a491c41d08361acc2248ff491b70ed48ec48c39246274c29289c88843106c21089ad118614a429785ad13522694001917d22ee236a43ac3e520f921ce2c8855e901f203c20e841b10e63aac2248eac90e71154434c4451d69203e22e880e905f15cc8ef8d4c903b0ecc206480f883a106c231880d88a2406a32bc1d903aa27ea2e0c6b7222a170432b420d863e0a0410647e980d20fd237ac3af0ca215943a946e9830e0d4a370c6e1089211847a281c31dcd1b8637081c31dd2113c77246e19e8e113c7a146cb9b3a35e2316c63d26f6199a303c6291021170e2d8879a89f71c147354297852e4f9222cc0e3236911360b68be10eee2f72221c0491f19082e164879a840f13ec1058099040e110c22684471c35110e69784431a4d081e27d820b0132081c6958e1708b238c2105c5c30c5a082c30e86211ece0ba47c884fb040e15441c683930aae181c7c78121067e145c36586e108a234ea370c4511a463474280818b063e299a365cd2b1c7a37347038189102d18b62ad8549093e099c24e46078a92155c37f84f68b87170c27d82070bdf34c471a844d1c89170e10384fb08a744ac69784531c6113ee27d80650aa2081c2ad84b48abb38d470f84431c8913ee01f8081040e15242ab84111ece37ac7c8444b88c2112471a4411882211542228e308823385c2248e1a840f156c2a485ef0aba18b4225820709f6039425180990931081e2f7855d0c5a112c24c85ef0aba18b4225803f00d602042e1841d0e92156c1cc85510a92155c0f586071ece082c28f80990b761ba4312812109ee10442308206889700fc03580810b860e5c1c2838d03d6387c40e86071ece082c28f80991c7e16ec31281210162449c6ea8e5b1b06354c2258df1054e0a0472286ad03622b8a2aec5ef0b86119c70f80990896170c0f586070b7637542ae881c8897156c2a4844b1792128a316c5c309ce34c22f7c5ef084612622f7c5c30bcb115472245c383d617ec28745bb8e921d1c20e862c8b5f1aec3548df889cf118469741859bda06142738e4b1c6212c46b1455d8416189472d823500ae37c46a286ad1c89143e3a48747083a4dca285c5e51a3d13f62278e068933116c2308e1a883f3614417841f03ae0744583441f970a07745524207872e0e341538393067e393c6f68dd11c12392c18f86ab0502316c77b90ef040d102e38d851684d3113c22d8e1684171d243a381eb0836181c2f041b58efe481a0cec3b7036d050626d85ef0de904fe30d86c90c6d01861c7936480bb0f749b7405588da436a026c067007a13f2015c31d06a6203401590850b7500ae407880d10e642142e140038e561d2c001802b00960104393872f009a0154188805d0216067450d8baf08c63b2417a8e9280bb01742288463207d017675e84491d7101560c681871d0500ae001874b0e5e1c9c3958055007a00fc2f1886708161c7c2f1810b0622017422a802b1ee501765d792db177d00ae27c90371e160bd426f8bc480071cac001802b00ab015475984551d790156231845d205100ae1ab82750e5618743a5800300c218dc09f8463031a050402a84990d8640fc7298fe31da6415c4a4802b00ba3eda02ac14106ae1d2c39787270e56187431b903f1ca62f347f186db021625242588f4d25b63edc1a98ef100aa203413f886882830d5c8e382750af6187431b874b0e5e1c9c39586d1207e394c82c87a1021625245e492db24963e14003413f86ae471c13a857b0c3a18dc3a587270e563b2469e8eb91292042c74d8e8b02fe017c18e813f09c21b2c3d08ec71792185474982f506a6444c108413f8e5634f44a48e9b02163a2c02f8357238e09d42bd861d0c6e1a7c750813f23761b0c3318e791d8e48ec6a2823d1d2504fe3958e9b0e963a840858e8b063a017c1ab861d0c6e1a7c76286db096239f43d0827f04161fa43ff82bb046a08fc7368e9280c311242288ebc80071cac0018061086e11242d74063815e1282030c00306ae187431b874b0e5e1c9c3958061027e1074035886702160204388871f0e2e143c99c80e5211e066c20781410d0207ac4a793b524f6046c031414181ca103c98980df26724f9436d918b083e0aa48d1855d01160fac85081b504d24eb2030c0030e56018409fd02108aa16ba030c3570c3a18dc3a5872f0e5601ac43380810e221c7c99c8061059a03b4166841d0962423c207844103d607bc13583b9077a4ed4988406186ae187431b806b0102219c99c871102161074001872f0e5601840a0850b09620324847819b081e1b6c37092970bc2009c3a4810d0b0204fa370c8df219e16fe2bf8513a76a253a285c0ed0283219c287841d0a26038c71091a31296)) (q (ReplayFast.packedGroup 6 0x3946a941f9871a15440e58d97005e39141038db11c160e142a483930bca387c2d8819b0b5613c41868e5d05ea2db40e180e31ac9015e6a987c31cad014e7539397159d00be03481f9005e014c6f884051c8a156c2a885490e8a1154231844b1c3e34c403580410b621142029c06903f200bc0298057052e038c9f244518f360fd4369820d81ca083215dd3811049015e02b85510a921d1420286cd0b850a5e23384e684df09a42ae420fa426026e14b8d1880af37c4029c4611bd900be0fc80690e9215242ab82b104de0d1c017804100a617fc3e191ed10ae19a423c869f0d8a015c3f4873309ed015e02b8d5308c2354202bc207041e015c019823d08a237541408d450576001404d87fc88a31384204420f840e396c6dc8dd90bd23dfc308929c841b128c0fa4053805e156c2a8911b00d207e4137802f00a601042ad8551071a15241c9855701ea0fd404081010dd607d425180ab01be1b8448541f58a92155c6d4405383ea010415883470aa2155c07a820f00a6102410693e510c21cb428d440988c23742029c5510aae014c28d8076841f15242a885b11c8a395c11f85ab176508361588397071a12c436c82a701be08342d786b11c9108362ad8549094606146178c030502399472584831ab507d61038057800e11846d8402f83f200bc22985ee805f09bc0fc8069040e083c017819100ae36c411f8e568323081c68d823f1a69015e158806903f209bc107802f08ca00c67088e48805f083c103803100ae001c7248d2f0bd200bc35888050fb6216c318860f0419015e230803180ae083c1038db11c8a395c69886b70bda00bc0fa87d90fba421443187ff057609dc20484790062396c2588d650b820642204c017008e0ac41a3838504ea10bc2e784091aca01c40438e670171102613b827f032334646ea4057841e0ac41a3855b0a92128c0c280571c8a395c6a986b7090630bc95086d880af083c2308056830b081c0c281911b69061611f823d1aad015e21b82b1040e001c7248d2f1aa21ac47bf861d0fb209dc84280571a32374202bc0570309083e1588347040e1d243a385ff0f8619a4336869f0d8a4edc1078409000e354472584e11ba110261588397071a0a9c20484651a391026103840908a2119468d4451847a119468b4409974e11941408d36841f081c6d88d311aa6396c6ea823d041d0d1e1038397070a09ac3e18d1e84df07e424c82418bca387a106c72d1c9d07e639b8068832309046a14069841a39840c88e4100d215442ab872f068e145c0fc8451088a34f41378e2c83f3366c73b838d072610240fc43478e5e140473b41f99bc20d1c1928bce82831b8c2f8814110ee18d43d18ca30ca207e2270c2810c3906460c88e2d08aa394a0c8c1910c3e13820c8c19109c308347304191802e138403487490e8e15442ab85f91b6617849dd8431002a389428d91c70a921cd483d8191115a14d44a744e180d20d24106874b1cc108362308e5280d301a469e820d08ce3982106c0030e7a01a469e85f709c2143c10644e1800639dc0348d3d1c2606341038dc303da378440b82f308ba36242788e2c841b114472040699c260e5c1c6839309c23804106806500d2019c6b482a51bc2366c19e827f134108361068de10c0e1d043da81ed102216ea303c003041a37843da81ed0e92398422d8e2d0c0e1d0a408c5f70e791ed67208409802e07b43a48747089e11147308e2d0c4217e42f0420d841a23d46cd8e13063a0e341c98209067a102431480030e9239843a1845b1282204471644099b36082470985510aae39dc28d85051e3d08361048e1309c238041c2838d08120e4c10687eb0f6a23d40858e77067e185c18f8741002e1d243a3881b0c3e13fc38586e31cea17dc2f083f31321083610688f59c821124729420d821639dc30b820d222a39bc2588d6889c3394c27084551c59138672988f50ab6152405f84491c821384754c0e5094523d62308e6089db128c27690ce8f77005c1ef822905b61eec84a81ad256a4d64013932926cd187611e88f4884f187421386369a8f3aa46a38acf03a62d32055c017014202aa428c017014e21425f5c9ff143e074c4f34a2394463acc5f6852b17d53ace298852717e1288e5118a270a4628926bdd3c31af523f600b860111f935ee66e8ce30a4e29d243ccd7b171e21e45884ea99d5207540ed8ac69d532a5c0f08b449d4f3a9c54b81df14013a9e0ea81d913d13a961ad8f789d2708a47494e9b81a24a2a74cc22905860aaa749c3e521bd21d62cd88749ca30f5c7284e8b86b243b2744c5851a653a0e1ec82c110dd39f6056826a9cf31ddc29c4e5186b23e1a71ec3d322a138ce32891829c430f743b54e1781aa0aa2708c207000e08fc6f64d1f872e347a20ec41d0ccd37e685585389b830d9491249a5876626926bcc6f31e3521d606888749ac70ebc695d2c7248d347e103826c97c73b048174bcd876e101a5e4c0d110692efe1ee878b24350cc61988f92975f0fa415646878dfe1a1a4e9c0ad01d927261679174935b48147b249a99a9a42ac92349a586b23b324a5c3e9250d25262bf925c89171c7432788910f8e122a491c2db07c638ca461c3b306ca494420783870592080a407c3a523d1178e1d5909d21f917561ed922a8b9b0f8c91341b58b0a06d2210c2c12159107683586688837) (ReplayFast.packedGroup 6 0xd1c01880070db207e4607403583da00d427e8e0d08b616ec3018e04806b07b4227846108b600dc01a8e4d00b216ec71840598c0617f4711403788c2113c0f68037002e1d243a382691c7638e43018830806b113c103860d00b209a471d8dab09e235f428590d90069016623081ed006f16ec7268603093100160118005052d00ae8558e58800b001403480370da600bc0118017072e156c2a484990082026c02684f10056020407180e521aa128c21782750b9e047a015c2070aa2155c03580650a3200ac02c409b8082156c2a4820c806f00bc103802300d2001401b804d071a0e14203869f0322073c04d83f31b4637146b985e90c224a7401a41cf840e0e4c1c2830b071a2f2c5e0833f0e4a073a0c8c3850a9241a41038393005e0c2c1c68407004601a43a2819117c22f0455981cf075615cc37887510f2622245ee90711b3a077c72a8a1f250e2f6a0c8c317070a1524834820707260c2c1c6840701360d2c557879303c24c4201bc38d070a101c2a88393067a072c01b809b08120c742308d94806f15442a48bcb165e076c2d88bd0800b00bc0348005070a15242a8838d0e8a101c2e14005804600bc03480370812001404dc4611c11001604d804d000a06442308d80832300d40c382f30fbe43941a9831f08c21c94727409b800a06446e38d8d02fe026c6b784f108b6372a04dc03505e61f7c87283530e4a026a0c8c0050322363c0fa8d750e4a0af470741f589e2116c7024191832207d46b584f108b636420fac035030e0bcc3ef90e506a61c9418f8d988323124c3f384610fb600d424c84f11b0100161038d9f0c2236942ad85510a921d142ab820b1b1601346b6818708b6369c02081f508f21c946de831f03221fac42e87b90cf6084443f8001000a016c6ae84b11b72142c6da87c30f5e350a0c8d0e503220d52105c611040e116c6d384f11ada10cc39285051b7900de0118207042600bc01180370c5e4f34230844f1c6106461f691570f3500de0178023006e0e4c1038385061a1d242ad85490e8a126402081910c4a1a740fc82c304164584754420b8932215c0a0805e83f311840fc41918c5e156c39f84590689017e2308e48806f00bc011802b8aa2155c28c838d07260cf41038385061a13f401b844f031638ec6e68d9300560c742928c84806f113c1054023805e01a42a88557006e017c398872b0046073c026851b10ce0644105844903f1082e71d82f51c0d06461038dab00af11240034023806e008c034805f0ab615240c880bf1d5215442a486d50bf21d243a280570b62082a0c8c393006e01a401186d500be1cac01787310322081c1c2830d0a92155c2798bc507260e3419f8207070a0c3410784db1c1a376c2428e70841f0e4c1c6833f1c0a372c2428e288323081c1c98385061a0e5c2ad8551071a15242ab862101ca4c4c69f863704e60d042fc804d09e612940e790d30282388c6ab819109b639a20c8cc0915d6025c64b414182824a6c60341418caa194464e405f806e01a401186d5005e081c1c285490726155c0c88d231a36109c3988d3b061a34e417a805f0c4234fc31b8d350bf213cc69384db0281017e69d8d23071a0e4c02f8d1c832300dc011806908c61b540c885f9211a08f20c8c45d1c35008e01b8023032107e670482f51c990646034802f03f21cc41038397070a09042fc85f504da0644690845d1bcd06461038191041e09bc22e8da684df09bc11f845d1c4509be5d482f508ba389a0c8c2071a46346c0c8879f1a71090639581f9040e0e5c1c2838d072604fc12081ed0bae4d2c19f86370d9e1e54136826f2766250a137cbd51bc50906287823d827e484a107ce0508ba348a0fcc207070a0e4c0fc4023806e00bc0348207070a0e4c01181f98e620c32011c069005e00dc1078731070a15242ab80230bf2010405f91c709ee063c6b0916e8047005c1c68385080e1d1c11e82070e920e5c2ad85490e8a09043cd86cf0c6a18cc136849d03f201342f0818520d2008c9d542418a92445a107c069005e0e341c284070aa215243a2872b041d08f61748731039e00f41c285490aae1cac11e818f01ee45bc0978d61017e13ca11ec38d070a101c2a885490e8a083e2e185570aa2146c433855b0d9212ca0e7c207039e36946dd82f71ad907e64ad850f0821073e6c382f505f235d20c2c207030a368c6a482431bed05de310931281370c846ee40578d9e19a201bc02f006e081c6d88e0b02ee015c17a82f31cba026c6c14177840e0e141c9830d0616026e278824080af015c120405f867e121202bcdf1040e36c41a38ba9047e08f402b4037806e34c42318e44806f00bc0fc805f006e0a6435a809b008209ba01bc2071b62382c6ea9189007a01046c18e1f05e600dc3ef90e502ee397c18f86e882ef042c2228e3480bf07e41038db1005e382c03483850726365c0bb82e9061a0c2c278803d1c3e1ad42f980391baa017c0fb87d9210a44f43928e5e82ef365c0fc82071b6200bc705855b0aa20e342a4839302ee0bd41798e5d1b0613c401e8e1f0d6a0cf46ea831d01c603947228d65039e354c24f81c309022dca0bbc1f9005e05dc14c820e82ef365c705838d07260cf46ea831d02ee294a225c299013507e60178e45040e36c470583850aa215241c981f9031e0c2c6c190690b620bcc2d58aef0362))) (q (q (ReplayFast.packedGroup 6 0xc76192831d1f29164e7e3831d1e6109f649c813b07ba255409d83d9127a100409d83db121609f449f440182760f5c4a0427d84fa06941d5813b07820b54112881f112a10041fec5650eee4b4213ec40102760f741fe859304fa46640ec88d284fb164c1fe8401027609f48cc83d903b222d213ec4010eee164c2c383fd0aca04ec1eb83db0782007401285c30eba491c2f7919902ca09f40ec88ba84fb0eac0f682d504fa3e741928f3284fb06940f681eb050209f47ad8f29103e04dc44a88b1047e1d4a2f7c59307fa17bc20045c38b260ff420085c30bdf46640ec88b68b87226c83a813b07ae170c4af8e792332265445d921903be23aa2e1c89b034a04ec1e082d5270246640ec88b08b270ff4200856502760f641eb83dd07b60f040f681eb1222246449a891d122a0ebc37985850eee0b5411289290b26170c44487530c9217bc3af889b270236fc11f8dfc8bdf19c436d45c3a0e220543af8dfd0502377a2c9c915126a24442ee85d70b9e19a434e89310b8619e43288e6287fb04ec1ec83dd07b617742eb85cf0f2a1d9433483fd122224c449a8915056a17ca1fec13b0f2a1dcc200856507b20f742c383fd12de256c4ac896b075634cc44d90750ea61c744b1921903aa17ba1fec5dd0b9e1e5433485d702761d9420083d907ba0ff44c689730b2649fc4c443fd875e161c0d287950ee61bc409d83d907ae0f741e086f30c620ff44bc899713960b5471e4631875e266c4f0897f05aa1bd42ffc22522450ff62ee85cf0f2a19a42eb813b0eca0f641eb83fd133217fc93f897487fb161c0d2813b07fa1e543b983d90782175c2e785c312fa1bd444490710eba1c0c31b873e8b870b541d783c1071a0e2c11293811c7a205444d88891caa170c49d89d4880317044a741858f66440209dc401070a103431c836106d60d2431885c108021d142ee85cf0ee61e54334893f12aa24e44a78953115a25041d5813b030a16140ec8651129a024470a890b10ea24f231cc401070a101a307c60f12d6193c4b1463188020e1430ec367080d184646e890b03aa253a307c6550ca226fa2ffc6511331100620085ff081a100620089390ca21e544a945ffa3320ecc2e083b70bfd100603c90a107660edc30784010b8246642ffc94f0bfe22b2307c40f0ee623746a6888920e21dcc2e087950f16253c4a9895503aa1614699890b0c1b037449e460783de07c41da93cf27920e6a2f6c5c10c0e1834456836b0a26183c46e81e10bd9183e0cc814f0a4a2742306c1a11159181e2e0894f0bff077c46e45c1a2c617022fbc1830312062c74045e1830606240bc8e7e86ef224444a87f50f5a4d5c1bb83fa8b8348d42fb85e1002a00940948607211e17fc476890306a2075c3c188d721f623941e282b70bc612ec2e045ff83ba074448f83310bfe1832198c789066117fe0ee81d1123e43ec4bb89af020a17742eb85cf0eae19e488b869d0aee17fa306c9b303ba241a303c98103ba23a22ffc667133a193c78a45f78bc217742eb8015004a22fc2fb87890f26234c4679235025222940e988a90b2a43ec45a869d0cf219bc45b85cf0bbe1c0446481090de63c622fbd2230bc222dc2e78015004a177c09488a503a622a42ca833121ea234c38088c90ef204246bc4331803a00942ca83308be719e43288fea8bdf194447045ed86d6250a2f0c5e122c6250a2f0c5e523f2242c847895321f616dc3c485ed097643ec89a93c5074a0fb42f08bd507f517861d2882520ea1c742f790fd0bc117be8ab89b68bdb0adc49e45e583a648d446e45e1a2ae26122e1c96b0a7226fa2e0c1dd11ed16ee0aa91ce8b5f074c45445938ca226222aec06d00ea1f32287c68701324bf200cc019001e143a2adc0d310f9155e15991208a1f165400480cb0391005e06280168a1741f499381f88883008400d844089fb08a4152909f11fa09aa279c3690335099634a868f006d095e12b8265073513c63ba878317c10c867c586e30fb246b4385431d86420c747cd44e79e620c7c79144e18b3a443a251c6670cd2098c867449d8e3e055428e4087810e010c00b4499a0fa124e1be9148890b12143c2878117bd12165fa878317b912061d9924088cb1c642c944598c7a189401b445387921624421850888a3051c0a880aa88971674239868f0971005e00b87f88883005c9de4433802e231a213c0170881104600b92ee8813005c9cd4393802e4aea1aac01725890d4e00b939e867b005c96942f7802e3dea0aec01702b90bd600b93308013005c00442bd802e4e1a10bc017042d0a6600b932e852f005c348426f802e18e2134c0172345090600b8680847b005c6af4213802e4c0a06bc01701ad084600b8dac841f005c964420d802e3492105c017260107e600b8e6683eb005c69441cf802e196a0c8c0172521047e00b811e824b005c94b409b802e0492034c0170e19019600b91f280bf005c8d34059802e450201bc0170bc1009e00b8026806b16646e44031808201ac218851f127609d2017c0e12291008e020842e800b008c24c802f0046001422784611c62118401a86f1040e0e4c1c2830d03da18bc2dd80770bfe00dc02f8297089600c40038ded1c9607e41a386b10e7e303c38f868d01e500de0f685bb0bfe017c23082970d4219c40f685bb0bfe00d4378820707260e14186862f0896) (ReplayFast.packedGroup 6 0x1c041d9828f0bda1e044e5460f84c6016c3b985130a0e0ecc2e085bf851e1e044a945138ee616dc24d450780b60b2430782bf0e021b844a944a3916a17742eb85cf0bbe277c3ba89da893717742eb85cf0bbe22ec98689aa84c7098c16682c900b61dcc2ee85d70b9e177c2518667117615dc98686bc84c7141c46f849b09460b3c13144a38bba173c2514263815e016c3b98e2501c219ec289859f07ca462c36382628a0f17742e785bf01c6141c33645bf81d2034c02d87730bba173c46f8e25219e19a416785be8a0f17742e790cf02861b1c334445fa05e2f8c826845f1d79098e2ee85d70b3e034c1af86cc80b7098c02d8e250a0e1c34144869d815e15fc2cf81f181a6126202dc50703e2098c350805b24460a2230ac7f511224e22144c9431216076c4a7405b8bba175c2e781ed03de07ac0e080d3217a0d7c701869d06fa199c02d860f015a09ca02dcfb91dea418c02d861505121ef2350c50703e217742eb86a106be380c1f2869d0b861c32350c6a10a0f098c0f882b11bea0b141648953127224f448583af044a0ffc4a3871d1112224483887f52492204c4aa80970a0e23721ffcdf51c4a4864308426383e20ffc1314403815e49521ffc6eb03e20ac42ee85cf058a0b2420183ff2432254c49c893d0cd222a446e8651075e08943d08d4d102302448b646eb83e21bac4088df5058a0b242018953128e24e4307890b127a0ebc38e82bf11121c04838924912a920460f88263917e23243a2881104c622da408c1f1117e232440882d0919348d43cd48bf83e21a8406989430bde20d43cd481181aa22fa366c69d231519ee701851287fb19548b6853883e3232416782cd058e0ac40f881eb127a24e44a183c50742233c33d882311120fec1a48e030d7220d41be8bd512aa0c3437883fd211e253a33dc8cf0b3e0b1c49e82cd1272089416789430742232415890710cf6375c4aa86cd12820c8c72a8671129a12e499c8811115a078c4a746cd8d72233a33dc8cf0b3e0b3c4a182c7127a0b3449c88c90d9a462c4a385390caa22443fa9269012219ea467c8d312160b3c467894291a70b3c46b894291930b3c06988c911a6235e48586a103b6488c4a748d39192034c48588cf83b61e4c4a748c9859e250a463c3af0a72195489948bf83da07bc1f3932a91771e143c089ae916f069c1de90a0872b0e549a748b58f021ddc4f048a98a92152c85048a58d124bd22eac2d50eb1141e0d383b70e010e5e3cb85d50b810e563c2877713650186163806084630bdc45241bd8996463c283851880c31a3445885971152035426582a900c2474c0de91a480c30aa438f83df231e0aac28a806107020e541cb82309163132c2cb843b081508c6118864704220bdc31a873e91531a340f68e16914b15f404d907a837b474c0de488583f6104219cc33906660e6a43fc2e124a521f601e804d004e03ec28d48778fd641fc2fd81eb10ce187c31b92c3084d1336266805490c70d5c9ae47e58caa1f92001c73d00061d0a249c1c9038e150c249416b8026003c0b5485f8356019495a485d9ece128242dc64f084a20ba421c103036520c65f58831152a0774598483183a2075c559467d8e3e19f2414c78725c20d8c38c867f0d0a0bdc39e421786ba085a40bce3f236115562a7855484af081c12b48118a8e45e22eac3b30ba901861c380608fbb0ad43ee479f859a1e7a403c57524ad20163bd8e888b770d8c2dd4441802611023ffc3d71d151ff62ba91248ff30d7449141c58b1a0712107c389041d11963c484648fd717ec9b147e9870a347a3f3c2071b451bd63c086f484870e9c95f4239848608e21bcc2891bc90dd61ba83788fbf0694620421787be085a134c59704d11c4e9d48712884f090421347dd875e4b92105c35d04151efe819914c83fb17d40fe42ff840e0bfa3dcc36926c11ed61b0885e842707c4109420f872e083a106c78704191ece49d8885035a06ac21e80ab004e10ac88e425f87ba1e2c156401784be005c41a47af878e3d423d1c2e1028e459a17ec7bf05f91e7e05892fa8ecb0df4701470d928623740f0894e8e0307bc0f8874507ba0e6a375c5dd0b9e199a374c3bd1cf918e61f386388dc31dd44aa46cf87ba451a362c5dd0b9e07bc0f5826b1a2a4f3a35ec9af0f0216dc4d54691886212da343c2d5257116be34385af0d211a864a188dd03a6242a2f6c015004a17b2348c8d703ae2292343cd4b11d9181e303813a8bdb04c42f642fd86960b5417e46398d360a9a2aac5550952145a131c3ff06fa07bc0f5826304e602b431c851307d21e6a31cc5ef1285098e13186390bba175c403838d0716173c25b814301d200c4251468186c64d7a33dc87d0bae007407484b70862005400e814f010118e61ff837d01c207bc0f582730cf6034c31c88dc8cf717742e7906b0ccd196e35e92468c7306bc2ee85cf0cce4ed48ab892e8c631ddc72a45f3859a03b22d7c1dd0b5d17be42488dd03a6242c2ee85d7211e43ec34e85c381a6211a2c9c0d310510c9679983251fe5041e16a810685070a241418f9689cf16143af4401844a09f633c8322827709f41b3840f080204ec1ec8795127224f415a8952880304ec1ed83d704fa0df40f881eb06ce0c3418584e7080207b418e8725081d139e00e802502ca213c08c8610863b164c18e84e71e55)) (q (ReplayFast.packedGroup 6 0x121c3e388910a821d4a3c6d39d015a271429888cd00be38623bfc9a70a46268a247c77f0eee16142b281a70832105c3c68f570376430493892dd06fa0e741c280910de24a1c3a888890f3a069449d848e8f1b14bc3c64791823223c491f835302a601f40cc478f834a24323c6c77f0b0a16ac3c7878d13451e3e2b284130832105c7c1892b034a1e744199219087226e48ed89cc8f1b076c99c892a8eff14d43bf407b8b36132c2be81a7039241f424c8191071a01ea3bfc7770efe23142d5878d116616fe32a85be8f1b4e7429788ca8eff4864460869d0c211c361a992428e03078c4d146eb87ba1e3c25545ef898617ba370c2cd13a513ce0a7811909e51b3629c82b32715190e26981590226190a342c68500691b163b9801911fe1e143bb878111de242499b89048d7b19c406a8f548d43051c0a8835281b7036c06b8009038d124e06b8492891f104c20b8921122624943c2848e87b745241be80d7038e12640a583db001119a600491968c23076c45544ad86e20f842be81c720fa055c2a78353095a17721b8c0cb06e1183630680548c1f1ddc4ab460d899e035a303c1ed1069177604d86a687b7153c25641ed819607b21cac3b707b60e5228fc06b27ae147a2e7c06b10c112ae16790b68033458c2e784ab003214944d345cfa2c6006425d89a2895748d425545bf8826105c2b791df0a7112ae8ab8019095616fc2e7860d11dd173e8ab84ab0b7e17744e185cf121117763c885b68b7f16fc2db87990f22278a2dfc01913621e344da44ab8956458c00c908f136112ae8ab85dd0032181c25585bf0c1b267c2e7c4c10b6e1dcc2e745bfa2ae16fc6fa85b7124a1dcc30645bf8b1a16fc44d87d307aa16342c791170b6e15143b9875d248e1c0c338851b24ca211a255c0190c0e104c20c841711e623bc2608df511b2163432784aa8c0f068c0d288ef1bea23620f6c0c5013625220d6c46d1eee132c0d681ab03da054c21e91a483db047c013842b09e900663089235211e183c88b85470aee27043038019267207b2308c669246a183c30881dd11e6236433dc577228919a630791571189183e25d860e8c7f038c0cf460f8c7e19a430785330cf6423c468467b8a4a183c847933913ad19a6307908f139918fe91a908f0c1e24cc0e989048c23074c0eb88a68bdf104c20b85ee83e315e40f8460f8826105c26085ee8b9f104c20b85ce8c1b193c30646078f06181c2ee8783074a104c20b81d311e61c7432784c123bd18362098417098220ba303c413082e249446c84c10b9d17be1d2856f0c9e1e0c8ef871c891f14e432a88910f8e123a2f6c419082a1c1428445e58af216c22efc103034117762b9856f11e5175e3278d4c8b9f193c41745c19162165c2be81a70996145c21e80051eee11cc23a80148b7f105c20c876c8b7301c440d44ad86a612b486a45af821a0d4a289c3a1262d142e2c285871735141e11790d489af009c094812f01464cb2251c3bd2291126e1f382c310dd12563c58e2088b344c40fb42318bfa18fc01b4015802a08c2228c01510f9109e00a885e8813005441443ff802a1eca00bc015002d021e00a80868033005400c43fd802a11421cbc01508b1099600a8264872b00542854355802a1eea1a9c01510a102ae00a80aa867b00542134331802a102217bc01506a90bd600a8352857b005419e4299802a0bda0aec01502b90a5e00a82f4801300540044289802a0af210bc015042d09be00a829884d3005414b4263802a09ba120c01504d108f600a82408437005411e40d7802a035a106c0150419082e00a820a83f300540fc41f5802a07d20e7c015039d064600a8190823f005408f4125802a049204dc0150135019600a806480bf005402f4037802a00da013c015004d07be1f383e3043507b62ca85c301a6218425a41eb8e2e48da09dc3d32101037634486dc804b02bc078401583da04ec4a180150bca242a00ac13b03d607bc4a18939074207b400a85ef0b8200941dd833121722554048877901b907be49c8943002a0acc30640dd81ba358449e8947044a0ff20f5c13b128607b48e085ee827707b41cb81ed002a04ec1da81ef03d61ba436289270f32466445641ed802a07b41448611027602b41ca41ed81a600540f6894307b6181c2a8907c83db098c41a8955129e00542eb81ed0bbe0fb40f185ed07921c3445680ad01ba0e949459289127224f44a08723129a0acc3828e551dbe37ec7cd88a306f2209a131c015072a250c13180e6872b00540f781eb239a04ea131c94f07da078c38688ad0926098c0c785430371098e83e81c906fa063c0db405b87763582012c5c124be17ba00ec38b0aa6135a00ac5dd0b9e016c00a801d0cd20b24289401d802a1b1c16782cd004a016c3b985dd0b9e19b424a801d22f20e5200ec46d003a1d142ce92df0c322294259838b1c8605ea00ac02500b6173c00a826307fe0b3c24d8395238e22940708f6e893700942e7801504e90ffe131805b0ee6126c1ff8507076616fa1ffc05b04c6126c3b983fe84c7009402d87730b9e00542dc9178804b128c84784a3059e098c02d87730bae007401283950d124b7c30c8dd724da49f436b837d02de1cbc2189153096e038c070819f229216ba2f6c94f0efe2552251c26300b61dcc307846d1c4a100c908933d0942144c251854b01ca) (ReplayFast.packedGroup 6 0xd3c1a88c8a8a1b151c86a44d189a21432416c1551d491eee0a987ba9053334487e8c8c904f132c2bd8dea90331ddc5c447bb8292009a3ccc77714291e3e3bb878117491e3616591748eff09ac0b985f5217d1dbe3bb87811525041e1a68106825f006c007812e8eab2a342988d048e0f0e8c1cf8aec8ddf172c37747018cf2089419188888d8b15ac2b78cee8b7f0f242df45a1877a439a131c7450b421334131466986d6179a308d0990c1f45ac40944a5a15643f212ccf67094909461288259073518363278651185502ce08b80b30339181e07d90ea8bdf15ac9c444f38202009a0f4c3c709e5006600c81e8801b006400645c5803217122f6c0190e0d17ae2b586f30ea914ee37c86fd0479090e83a9389223e14ec12145bf878a31f219ac3d30669169e3bb87811a2115063ca85ea89e70f0c5bb433d8f0e0cf2272c3b722d113861ee878b24550b8e84f826b09fa0b8c12b44bd8b0a1e0491e4497a132424c289448f8f164662244c3671799086e2ce84e50e1e086a243c36925c510d63cb8e24867b1864344870f09d6073c19e86350dad10663c490ba882f0b04209c36722750cde3ca936c84a70e943c182b720f1028e1a983368033028c00c81df03c2106420b843504a6104c46089b50b0a4a3c41f855b01a64a2c99c8135134e17b44c94413886a37d4129c0a30032077c0f081d504a6159c0d18419082e248449b88ab08260dac2c2928f0ede226c4498d33122e179c84c8912886b028c00c81d506be2432129c01904a6183a209c921115610e44994253814600640ef81e103aa094c49088ab08721e044994253a32e04d43b98def0e06006405181e103aa104c2d392ad00321e0412989d6882b1674270821b10c61392209c25f175e2482205c71b0e2200da1edc0910c921e821b9c361106d0ca604b921484c710a421582650c1a462a129c0a30ae6068c20c8415082e125a0d6c57b035908362cb843b0816147493284bc8147028c00cc01912a106fe1de80ad037d028e2b2820d01461b12106c0a304a624242ce820d04c623bc1ee825f06d61e2c02e910f11f6086c291886311f1098e051825312120d7c0ed88d884a7028c129852911f5094e2c280a304a6241410684130832105c99c88d9034a0f543b6879d113620cc3af8d3311ce1af447984c30912121c0ed80910c92194c477842111c5094e051820d0a5223ec99c843911b2076c477420d814614d445340db887a4f8a051c48f0146036c10682530a6214ac4e7825f1389094e46a88cb04be148c466420d81b6083446a88c11196148c46686110e2e16643c28def07d24a349938787117a23441e185ef118a41ac13188b311720ae41a585e2841b14c438040db8b5a036c1db90330b5614d446a825f0f162334129912f115622f40b4813d1e99036e2d5853511aa23040ed88ab273a181c45985bf1189028e24785650832105c2d280a3041a22243ce81a50652036c1ed878e8653159420b84190b4a123c10688890f3a069405184d9065108362d68565041a3d5c0dd839d0ea21bc496e83730a52269a1b9c20d09b2028c0ed83299c6e1eea106c0a30b5a0ca40ed80db1e3a0dcc87e820d131d0dce1ed892a841b148c87e89871296246a06dc9c3124a26e44a585231375028e2d585ad0b4a15942098419082e11e42df87990c92193c40c854101461e744198489012249c491f9053105220b4417852321fa261c4ae82ad077a4bda051c5410b4a16b42d588190aca1e6432786490b7e11e40d280db0efe13cc0d280db20a616b41068047014610d42fc83730cd224aa1b9c5650b5a0dcc3a886f10a4643f43c68119104d1dfe4b389711226148c4a589688a8316942d685ab103215943cc864f0826106420b883b0122122441987c70f3a15043a886f1216a06943bf84f3939e24dc29190fd13b213cc4c7477f882638ac41681191aee137c3bf482d8efe43f4416483b8b4a16b42d588190aca1e6432785bf082649c491f8829105e43f44169028905f49c44b389cd077a236c0db89a3022e076c495801787d2005a40cc5650f32193c32485bf08f2104c20c8417111222443ce87c709120244938923f10520834715877f082638ac2b2882d1032040c0db8787077a25b2416c787131508369389053041920a64e7898f105a25c2106d23f034a1594414820d1226246c416c3bd243a2062106c52307d24a1c4c389d70f0e083437986031ce520a6938896712560ef41399197036e08ac08b8008904f0da418848198826106437990fd0f7b44a4271478d930e262c38b87870e711dfe3c389cc86531dfc3c6894b0652161c12f89208653252c2cc85650826106420b825f1346267c490857f20d63c740d2896113061e7438b83af0de620ec44484e30ea2040c3b9832920d11e3629789ce8eff1dfc5df89d90a46273a247c48f0f19036e86081bb24e2244c1bf837d014e027406d47bb937224943d9c76503751e36294878c87b72524057857f07b51e363c689bb243202bc4d387b303b624b23d9c57f105a20644d381e3119a0f6e05a810d07b51e362d587770b0a159420c84170b7e25a43d9878d11111ece3bb85ab0b7e25a41de85650826105c3d984890122128c0db857d138a14c487e88cd0232261a3d9c5650b0a1ddc2d585bf12d2106420b88330f1b1e740d2878d12591e662098419082e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc99f412782c2049c1968283148e077c0ec8adb16b2190c2cd928d18921ddc1ca8c57020e31a2196c12702c22a040ef81d9162a2e4c32185410b364a3464f890d072a33040838cf4850705846fa8283024e2882141c777024e077c0ec8a9f05062e44402889b20ea2e4437a8b47273a14c45c5428382c20b3c09381df03b22a7c1db88d3171645d419b8b67020e2dca093c161065a049c1418a511906077c0ec8ae516c6190c2cd928d18a60e5462e8781020e31da141c1611bea049c1418a0303aa27ac0b0832d0be61dec4058a2d0dea22248388e590e06170445f480b8506049c50181d513d64e7445f4283824e076414145f3949e077c0ec8ae316c2166c94683950c861ddc62d8c75020e3142093c32d024e17cc549891702c2202c51f8225056a1bd444887f5102602445f288e6901717cc48b939d11cd17ce3bb81271176130c4028679113e1ea42f98a170b0a22ec0938917065a05849ce88b50a5e202c1d58a5891770cb409383d30b0a245c2d188bb11da2224838875d0e06170454748bb865a049c48b85a3273a2a3a405c0ad033a435c2a382c9264a0d9c4d68113179a18b41c491f111d6009a093c1611bea049c0ec8b3c824f1ddc2c281d9122e058448c84c3100a19e444e889f10161ea42f9853102f2062c45d8b49116a049c1d58b4091770f4c1db82c921ae02b49ce934d0a8606745ba88bb116a1c0c8524919865a076459d491791ee058248ac3b1116923de6fa85da897b19e415a84bc9183130c33c88f6865b0cb40b088c10a82245450c4541859e150248ac1d9065a2cb2460c8c113d607546fa8a029183077c0ec8df515310cb60b08df502c21e5416791750a6a176c255838912122304167840f13fe42cc50b8539111241c492384bf0659244e4fe81d51429244611e86da921b1e04680490b89560e248ba8908920f0f5c38f890691a7165c1db8be522960d4c06788d301dd24261db80ad0dd242c40ce490786c24dc419b4905876a240e164934c91ff02445f248fd8a722d3a47cc71f06c24bb2141c53514050a061d888f884ff09fc1418edd05023b6a47cc3ab153523b629c8a3c865b19c436e92831fc643cc19648bf8a6a22fa473c5350a5e2a1a35bc3d3140509fe7f08fb304fe3baa0b0c6b702c21e140f181db03c2291c50589f30d72034c321855b14ca01ec52b815902be29ec9c68353056203b245bc4c5172122d63ba9350827f1b2409f4713916e22d221fc71b087d125e3c184968147004c05146b788f223f21cbc78311f109b68c98396843309b410c46a58d6e1a92131c1a904c50c061dc8300899b1d1c26646858e26344a270c7870d090bfe1d984e08583179c11483d905824ad41da82fe86ef0e841bb435587720d52459c0bb027512361e283c9078e2d8a0b0c16111fa239c5374161891a23f453780d3098a058466b8cb1114e22cc0ef8b010c8601ec47648fd897e123247dca6f098629da47cc64f271123be05691e091d30acc51e4185844a061240cc9eb0bae293a2f9c65311d1123624681e303b627fc40c80d31c06156c1be838902b2057c2f94819891a078c0f089e68aaf0e842ab46cd874a1b32246c48d1b0a287c0ec8b5716fe206447c928517120f4c477939d0b822d1438190e90a7123e638b85c111df14c45c04819891a287c0ec88ef103123de1d782b520f112360698e030ab60df41c4815902be17cc24681df156517ce1a991f1036e064401e80e8891b034c246807b274512365378a45251a298c1af8a790eee156c0af815901a616141e585630b2e27c41d8935114ee17cc5198539012e1954444889120e21f1c3af848d11eb19c4479c469097117ce03285f291df07643c0926d170d01ee2be859b00f6029c24c48ed991a041c66846438b36190c47680a7013a035c0c881c891db166c32181230926064406b850c830b0eb40d182d5030923ae067927682470eec09181b691d30ad435f48e783b22dfa472c64f1889238e47093d28a1b41f41c4850d0931238696186fd006d0e5e8b2839691bf1cb428e464d8ee61cb4376432d85023eda136cd190c9a0cb428e409981323b5c13644298af610a427a48dd8e8e073c3f448db8bfa0c4a442d0d5110a09ca17fc2ff04d523661c7810100b1235e2cc930691ab08ac86a48d380ce01ac8d241ad8b2e06b2468c2711172199a43fc15b10fd233e2cb84b7096a470c2398623227d0d5e38d83570c6d20e62e38838919b0d84396851525e5232e0bf8e84827f459409f46b1a2b61a9482486ab209d1a9635286b120951f8e0d587e2919343240b948c58e5e1b7a20dc859083523063bb8a2a917f14bc52448bda3da433a21fc43f00ce147245dc54510a2450c28b48b984e2180413546ed8b2e1bb4002839a916f346431092cb23911bb637685170a3610f486248b581e61cac31090c70a3922ce3bb8cd8915b00f48b748ab88ce116c75647138f0a1ddc3c08cec8c071bf431a8742843b087430187129153132c28b8075231d229e3c38bae90fb0104025819890df012c09840b7816e425a431c06d218502de0d3857f016e13b623684ec90bf058c0ad8026907f20fc8bb48518a8a3dd241fd1d125b90c061c783008ccb199432e803684b346ac12c483b87920f4c99d483782be064402c90d4905f20bc536834b14c105ee0bd93e2906710ec38d851c905f) (ReplayFast.packedGroup 6 0x19bc5328a7d0cf229ec38287610ae61624264889b08a61db421b84690969094e1298a2703e209bc53b835f14f247044f890fb148a0c8c539836f876209f62c488b484a7289c0f8826f2382094c4fd8571238227ec0d1859506be156c06986b906462a4c09a866f14d624245458a850b121c1472a84c9113622743b687a708d244b4284425383e2289c13790fb06be094c528877d144e43ec52891c10d720c8c40c90ab11f5094e13786b904a60c8c484855b145609f451243239c060e241be80d30ab643ec8bf815f02b2151c0a18065106e18b423f80e884fb04d42c488b506de0fc49b5425394da19e4260825284df470441841f1944e09bc2ca90fb04fa29fc53b8a3d149e19541af890911da22443fa9269012207c45d8427d944e09bc87d827d14de28cc52283af11d20d7c53c89090982480a13eca2704de43ec0e083a50f0609f451a8a4705721944112835f150219e420c8a6506461fc4411888924d21f742ab90990e9e00cc0f28f8b0fb61f5a13eca2704de1e0c1d290fb06be09f451f8a2d0cf223a42dac4c120f109f61d287830e3a22543d688930f5622443fa88890c9e15bc87d82b90b6a1ae470193c5070e0df4289834904fa27ac521809703660d2c124810325b2290213ec2b9044a49a404b89ef04fa27f22dac3a50f061c7444887f5111241c4327857921f6165435c80d322fe1264048921511f6294220cd0fb148e4a341f08a7d10961624459426f944e09bc53f8a6f146a282c1d286510f06074c4f985790b6a291c0d287830b22106406a866f22fe2a0453d8a7d0b1a15ac2648d2b11ea47aa2dac6510b2219bc2da8a7b150215ac194c6791a5509be513832904de29dc51e8a130e2a293c2bc92610af2284c32a83a50ade14e444481a50b22106406a866f22fe2a4c5428a8b0b1a34ac264867111e61e72137ca270652193c1378a33148a0ebc504856f0832035453c89090dfb34ac338884684df193c51383290ade0e943c183971122224c3fa87ab1256240c5008a0313ca0ae404b81b306ee0924081834903e60bcc06a8a0506221be437e826f108d240e2b7864f03a627ac0d28783074a164420c80d50cde27f44fa858d1a5619c40a184b922fe11a448189f6925748d45134903899247aa194c8e912560f4c481832914ee28f4509871511da0e9432a8225118e1b340d288891122205417587f514be4a0493443298ade193c33c83291466358c50443298cf2193c2b783a5072e34ac44887f5246a0ca2495c92b14262a4c9048714925724ac4248a789257193c2b783a5072e22443fa92350652074c42489fc8653280419489e491d324ac4748a7692570adc15a8a328e2b29dc0e989fa8d171a2c6968715256524a60b48f32924f1e2c3bd49258f160a3a18ad0bb24d600a439683150e32172409c8cfd1e6d04ce09981f49247163445a492194861c14525491f93de1c144fb491d8aea13da48dc3bb237a044c1a991488557190c1554919869627ba48bc0d301d9242e811845d1d7517561d585d491b723241c788da9213240c53c87831525240e3ba877914ed23ee4818e5511f629a2481ca8921f6292a47dd0fb148523ae2b7839691cf0eac3ac8c5f044a3072469d19706e220d40ab83530247048c06b48cd845e009a3ffc35f0d091dee1db910c8bbb43e42e692cd0ff112b63bb8b28805f4b7c1be86190d12167425b906722a607d431a802f0db901d6069855b028612dc95291bd00ea0af20fcc371095a03140fc85dd01360dfc053835302ba472a155c3bd015a0b342518123036e435c089854301ae0aaa165c2cb12151dbe15b8ad08ddb14e4560435986b23a3a326c3b522d1179e1da82c90f164db2251c0ad077a4c9425181b706e215240898059128917466fc81b48a7f0edc9a641679ca21ffc039816688e70d842f342c1858214fa1aac3b712050aae0e4890101cd0aa629c8ac684170b3c1b9416184160e641aa4127809228840ec8127009221d459940798ee62ebc3424049824e42f402480618a6a27fa024c535024e076c03080490ee601e453b877b24ea29e203cc12707b21dcc156876e8093049c935806103b614d409385a300f2361447d8a770f36193c02485c920a9012616180ad077a012445d909f0ba218f406a82a92626039a03cc12707b2018429a82c500f2069c5e683b7216e0d841b3853f02c242cc09383d507b20b145e690b70e5a161c29c88890fa241c4923867101aa083446682a882c3069451f8a3d145e28c41ea83ab05aa1c7444488150446193203cc2c507b207542c385a3122627ec1ea864f00f2014c37a88890fa241c49238e590ce21c0c06a820d05520aac1c0910d119a490203cc07907b208a488583b50bce105c396934d0dd901860ed812702c201849d1416182c2049c3ca847282c3049c0b08d8524f2435a45fc655169d11ce16385970d1a482c36e86db08e618d433648bb877a02b4161909f0cce22e61de8229015a22e226bc2290dd10b8e34682c701aa4932024c3df034e0ef411480ad0586082c37482e3036e081c02480cd0fc6135a44fc0c7019a009a405c0d505c70f7c0d383bd045202b416182e31d310d561ae83548be700ec040453f858a14fa2a0d0751cf114fe1148908858302b416043958ce2385a196c0ed01de00ec05c416187b208a4937412782c2097c093428385aa)) (q (ReplayFast.packedGroup 6 0x1b1c32f865903ea1dac1be8d610d95003600e8253001a0b241628bb3178e2f9c5de8bf517ee0e9c45a858d1bea2ce2006cbc7003a094c342800d056207c4161888317662f745f38bf704620e9c22541f184a6003415881f089df090c412444b8ade4f6a129c01d059a0b3c1638253089a112c35c931084a70b1c16782cd056213bc5d98bc717ce2ce45de87af08960eac29c81a504a513be00e84e9859e11320b7c013001e05ba225cbb317ba2f9c3668bbc85cf0234173431581c620d200ec35f0039089e1678924803b00743c5801d059e0a3a00ec315001a08c400e80910562089c1618883176612145ee8bc717ce2fd41bb937c844f00340b882d1015a107a0f8c22703e10c5600e80e1062a18d4204c787089607d430c43158f0e007416682c70122480415886490d8e4b845d98bc716722ef43d78761075606949194133826622ac485413388aa11842318eae803b0074006813305860ac418a84090c9e07c2204cb8f03ae335218acce903ae2e82113c22717cd04ce00e800d0266220c0b8831484631dc45ee413385a2007611886d5003a18d409986188463007434487870dad00761588649081200742e486c7046205c4970836c8463114c2e486d30d8e0c1c01a82310b921b1c3698035060e03a4365802f019e10c200ec64905620074204c2c3059a00340f8c48517ba2f1c5f38bbd078a0e941a881f6803b00740f8829997ba075c59c401d8b921b4c3638307003a00d40d0823180fa038c348401d8b921b4c363801d0da20c1c3a2884b02360efc20487410e86216491884ef053213a411886410abe1d9c1cd484b8e8617f420d48338152498a31dcbdd0c762fd2094c00f025114862cb87bb0a412066843820500fe0682146c2b70519205e039819e8fe30b2476a42f7a51223c406b40cb801215142a181cb03920e1c06580d705ee04023edc07f00111f6659381d317451f5e163868d1c2d1e86170811123951e761598bbc8ee30d445e34761978e0b545e845df8bbe06ca09dc225056a04ec05d92671c291a861ea813d0e0a453c3b0469786c646da33bc3ad249d185615a92328bdb1dcc14743f981a6167c1fc44ed81a6167c3d083f9a31609b48b843ef8856127a1edc1d716d9091634b83db04890dd683882b908020dd21cbc3fb22420f24640426384c6433a199c58d26e9070e2ce80d503850c6e2cb80af034e13b20e1c69b2315045e220807f063500360068be681270d6c04940d9874a0d2c12193d8801b2f7406c800d217a2ce2006cbf501b200343ab868508a615bc1cb888920e22ce484483751caa0fe206cc00d08a617b45fa81c101b208a416188170d9503660e087570f361a142e488830d960fbc7f783c9074a15bc1cb8d2b23ca222433890711cb21c0c06c923f0516424206cc3492622085414883df01aa3bd415781c31ea61a840aa8147066603648eb8027263e045c0dc45ed801a2fd42c683a5116a2ef22f4c0cf004d17161d288b48883380c2ad8389028a052c004806523e10fe699c8bf086eb3164987837487ef0f2484143ef85722eca1f1c2d506964ae21bad33919890c6e2ad80d3028a052c16cc06501cd0b5e3dd8832801b00345ee428b81c2050a0f3d27102361a840cd400d88a600340f382278c9e2fd20f3cbf703ce2fd2101cb2503a62e820f3d1fb03ce0d7c59c41e78f060f1c31d83a50ade47940e981e7262238fc55d41e7874a18ec55d90d70a86079c33885b483ef15bc8f241e787c64412006c00d17ed07961fc81e6812b07947f7400d97ea003404a90ba83cf0fdc7e041e587e6405204ac00d17922ce45d98453001a02544418773078e00a439687250ade4e2444a81d30f5a144c9888abb247e11049e89347013a02f603e8026812b47d4006409385b64d52006c00d0b92220c3c18770801b2ef43b982032556114c2e4888306ea0034049835f1699024e15b83a50ee615bc9c488950f5a448444887f5242a1f7404b809503ca1f5c3ed81f71f1617a426091b8801b2ecc15b87730ade074c0d283a5271222543d6912111221fd444482270fee089490a87dd102a024404a809303ce0fbc18d82d705b20c64735828d05161cac3928677017a00342f687d90b8a3e2c2f4905c87df321c91f8afc86eb0adc955839f0ade4e2444888950fea1eb4890834b182e48543ee835f047206945bc4203a4fa114c96b88830ee6080c0d785711a8e074c04b8b5f0c2a49a2101c77311061724229871925ae0d8c168863b1f820fc41f7879d0ade4e24444837515c2313c3f8811907760b6c03f820286eb18ec1ba8c0d0edb16743b643758fee37cc1f1822506ea20523cec3e317662ef459c91b30f391fc61b18ae127a2313a3d3c2b718011e7615b83c7034a08943ce886d09821afa3cec39f215e1d64175869686eb46cc1ba4253844a094a3b8c2d10c763fba3b6c3e321da3e1c96687708ceb1304978464b821e0474013463b856e2ef2235c22b23e1089e23586750c96089c31d47159846025c58346b787aa1ada284c13d0b923d4a23fc3b11a5511a61d583b113d9114e0f89163144d10de3388d2a8833156c069855d028621843e641f1944e423c0f8426f8caa09bc29c4323a64614e2137d1dd1121094e4639245111107c651381f104de094c5378a7f238227cc0d190fb148e16541af855b01a61ae41918a81026a) (ReplayFast.packedGroup 6 0xf6a202c5351406075490c89ea867701d429a8a4503b6280a173c05b083d07b656082b915c5071e3c085d680eb37d41738075038e4ce42948c90838f0b9c03a853514a904560fc81ed022a10140e341eb8ce207aa173c35f05cd06c60d88f0e85cf129c6fa84ed0b461e6c276814f06d2032c0d485a305ce034c2cf8e030ab60cec176838706fa0e340a2842b26b202e423a84b9232610b496a444b856a112a276c3690196034c2cf8e030ab60cec176838706fa10ac9ac80b9213611d40c784b9009e180c29d92c0894f01d42538df50a6a13b44f844f394660f4c53b88e9089513b681985a30c8635ea271c43b0fdd133672a8a62894f01d40ef8df5143d128e6fa8a788927001449d44858a560bba211c67127d901d603a8423090a078414b8ad4890b108c03a81e314810a5e069859f1c06156c1be814502960d4c051850d052d108e211807503c2156c0a2814b08560d4c557442b9c060e242ad8e1923e21f6a211c35f00ea078421181270a6a29844f68a570856296a225c5850cf2194c435442b8b0a0e9445a8a5f01a61ae452986e10c6228bc2a0889a8847078403a869d03c627b220dc0b10cc64f2c3cf407580ea106c211842b0196143c0f08adf0a462b72215c42303c214d41edc9eb20660f6a211c14f024d106e176841a85cf25941dc82e68837016c03a81e103c627aa1edc3970a5614c463843979492148c5254375856e2af2185c3e105b60d6c315407586be01d217bc2b30edd01d603a830b03c2078c17b81e103c601d42c283a506ea0e5c09383db0946475405693250226124c06b8405a62a03a21edc9fb116a27ca1cbd06b13cd0dd615589e686770ee47018441070e4faa185c3b91c0611041c3811d03f60da418540758f0a078403a80cb0676053c4b28b230a462c7219dc0750196078419d814f12ca2b342918aca867701d419d80cb03c2380c99c9089070e0df455c85230f722c341918af8867701d4176d33901a6167c2ad814b05d901d60f081e300ea0bde4fe864320662a34177c523150d01d60f081e300ea27a432190331472148c51b407585de0bdc819812703c61ae419d867100e90cee09383c509ce226c83a853914fa0bee2918a7a85ef049c0f081e313e614e44449071036a1ae448f42ef83c2078c34e89e68197424491f80a7013a032a0a7c2f7023a0bdc0a7807f03310bb68b8886123150bae73c90ab0c610b9e1b486ff0f7246143a1873d05be4d6a153c0b10cc621743cf40a5816a25246b0810d06fe1984052418183521d141f481811bde20d417391968533163409e8705065508ee2b983a7012e08ec29c8889112620543d582ee84c70b541e59381094d08de16a83a7104a08dc40182fa841f083c153423b8caa025c9a48538846f208c412881520ea08ea113c3d50b1a06943af8d2b113608dc3ac401d80fe0654279400d978e00746fa82270532007416782c5001a486416482eb051e11b4202826318022d34567857318860eac33c92491a56226c32487cb20ea43f461a805321e2024407285de84c70bac1138299003a0b1400692190562098c84c888920e20bb459c924917ed0bb600e82c51779098e328939115c22a945939335044a163433c82630ebd0bae00e82cf17e9089e113801c8533007416785ec84c7091444d4253a31a1334332401d803a2f72122c3ab26fd08c63fa889121310536236857b21e2458486740c5828e4de200ec01d001a03140a68231058602c48358aef048a077452e84ed26721062122c35f029908c60a690bd003a0314606814d05da003434e8c4f074a32ac57790991112077452e835f195a1ae41ba414d829a03145b6800d03a62bbc057857f0462297471b80b5117a100a0a6c0c5001a0534606906b018a090e1218b6c829b0ac40628b6d078e0bb41d2801d195619448f2856b048a3282062c00d04a60a6483580c506920d449888a272516053431f40c585320b0c12982ed003a003406283c9078a4aac5708c8125ae077452640c5858602c41cf82b10bc603140ee8262818b0ac41fd882520ea02c416180c505d63534324918d17d90bae1758b18818b465c41a80c5157635343248f69144e00242158bec84c72c6413182eb8af613b2131c0b1163215ec131429984a642f400e82d083e3089432881f105d608e430a425385da003436580af0afe35844a4837f06fa040c14c93110462094c51390fd0de615ac2d4888f17e220f426484e30846433a14cc6cb067616f414c425384a60032052c027018e029214cc00d05620bb42f1829884a708c4365825317d90cee006833b20d61b2a19dc01d001a070c168429997da38dc14c8a2685db007424242478afe0c6a122c00d056247942b98aef1c6e0f6c52e424383a62bba00ecbc717ba0b345d98245074a090c00e82c7177a2fdc35c83c5001a0ac49888bd1048e178c1fb81a317da2fc455d82bb83da01ea122c01d0899090e5ee801d058e003416682b1074a16f45d98b39034a090c1a48231144e1b2c057857f1c6e100c44686d10da6106a0f8d22d05da07c2121cbbd044a05b42f1839717da208c412857b102a42bc83a8243048a1924178840306762aea00ecbc70f0e375c1638bbd059a2ecc00e8b39034a4c1412342539c6e289a123cbdd078a4c443b082bb0aad07c63028246803b1dcc6eb800d0ee6007420186ca803b))) (q (q (ReplayFast.packedGroup 6 0x6160c2875503c2129c6fa933919b5129e3aa81e1030a1d9c6fa81a305d6323c85e86b918c232cc2538f588ecf37d46704755830a2c7499c8b170eaa37d4581475585d62bac56583a7217a1ae456e8af90e870acc369c34b07ed061617686d303c237d417585230e8642f470193390d720f046698c2118c6061465a474380ea391c64846d38a464ce455c4605874e2b6c5808af705660d2c89041818f0e0602253cc1f066a32ca17bc2b3155507b617b81ec85d7129c30281270a6a120417585a30da6107c81984fc8da7129c17490bd0809181617484a7080a12042d190bd05cd129e17484dd094e48fc053809d02320eec1b486d327a1129e2408d9c817305bc4e390cb0171120617484a709021012279c53509e513b62769344894f0ba426e896508720bfc17492170092129c17586051676160c37a888920e24e5459e46058a462d2226ed0bd00e90bae0ea81d903b60bac30289f100b640cc26e460585d6076c30290330a5e1e442948cda8c0b1d54175c2ff03b61d0c3b3805b20660bac26ec12727850bae3b390330e86016c0ed876f01261e4426e8c1f19a232cc1758cda89bb1d9c3a18791247e024484885470a86046402d81db09ba148c174920b0c0913763b885a30f3617242918cd319ca195426184dd1e2d1dc62918c208edf40cc0ed8ce10f22148c67347678e861d560e08d9c8e870ba41d983670e860ba490b852900911d0e92084048e7b06ac26783da8bbb1e2c2ee470f8dea23f45c846d380fa10449a946c791ca30c233fcb990a462e7a315c71f105917b679985051fe513ce2798a152646281a2d3c4850ea913f65068523141d13ce5058539140108be11780c708e2028486a408d811a0e4a276c207061912061b38480899b1cb446244b9a77e4b02225c4cd14f10f9646690e081a303441f281a9058608a41dc8e9301624aa427e440580920cec03a84050896075429a89e709fe168c8198a22895b0af40db444b8a6a112c4e48a1288970bfc50a8799261e226c83a844b13ca12b42eb8a0a895b27941b385ed1a9a0b2405886491ec9112e81985231419101627f85a31b0a40cc03081db1af50fbe2bd846d019e032405583ef004d0f6e3a2859d23c50eb65cc86f516910d9653784f314f109361ee881c809318144e480490c0a0cec03a8b3703b207541268a251c7e2ae2126cb3703aa07641e881a50766112c1b283db075a30f45908f1d023248fc67c809104990eb659b81d903aa112c1ed8405159a159417f83ac880b0d941d984ed247e029c04e909102320d941d9840488970f4451c8a8b13ee486453e878108960bfc54643db8ee649441ee85a6875b177c591404f829a12e2024c605067601d402783ad08f210e402443ad88f201241b283b3075a0f6c1648407070e1ee423c8049032e07542978ab687b711e40248365032e0eb40ea825f095a0f440d283b30c562b4429c83af044a222440a82d307b614bc58d462b88f201241b28197075a075412f89650d8e11e4024819703aa12b41e8844b0cfd0936112824c875b2cec23c804906ca0eb48c883b30592101c1ee81970ee62a542eb888920e2201459e43ad88f201241b281970766097c3c7862b0da20eb41e583d30d022df2368cb4f16a20ec4348c58511690eb60d1878f0ac6089404b83ad0c1e23f444987ab1086093232fc7f50ced093629c83af0caa0932315ca9715522304553404f8c0a0cec027862b08720754348877324a20f7432f8f1d09591a460ea825f0d222ad41b281968d2323c432c8f1d104e075434886c78a5e2b2a348cf1d104e075433f8abd0b0e1314719467f8a5e2c7232fc777121912b63c084ac85af03bc076807d0155065e4788119247e027405383530f7601f40cb404f8c0a0cec03a862b16660d9447883b3009e0b5a1edc12107b50b5e1b283b32586197c16480b11eca101c332838904d607ec23582d68cbf097c3c788271e3a2cec32f8b3d100a226c83a90990a5e2d22330c7a50de9197e2978aa08cb30b2405880f108d602f603f80bc809f370416784070712013c03f807d004e02ac8f84633810e067a315c60500ea18aa092c6db0dba18cc092462b824e48642ed460f844a0ad430786f48c0b0cec03a86050c56196432f81db0cc207845518e3f247e2d2c048878504dd198629a8a0e8cbf01d419d86050c5619640ed8b8c8cb32e0c669853b034a0f441b481d5160a0eec08c8e3f247e30840488225075e195412690e30de249ec89b81f305a63b2a126c889112220543fa82d325b2093231fc53514f918ae3028075024e1e446ce44b38f0e11b445286890b3a186427580cf09661c3c40d81250dad18562bf8403015e22f2302c07500b63672301c07f004d17b64f290991401137626e87e48bbf19441d783288a8302c40b9453b8a6a29ca295c0c909690cee03a84a716a60cec0ea8ad503b6311c7ab852f1895129e19d80750a5638fc25381d5155914ae25381d512ca14ac298c52f15b914ae4b287910a5214bc63844a7894e14ac1d982c9214e0e1c3dc850c8a572594286c52f16b5129e25381db03aa2b6470e879118c2148c63144ed870e4c2a253cb5703c22a6470e879116b6148c5ae442d8cfe2382202cbcd01ca4c2c0cb855d08210f6e9a9908a867701d419d8b5303b2290218dc31b212d0cee19d80750a6a280c202812703aa) (ReplayFast.packedGroup 6 0x43041a941e98d1619fc00190c103b607a213dc7d107a2069416a83cd102a09ec14386be8d4f0e948f3468b9b3a19fe0018661888201fc06980a901d118fe15b87668c670b0c3f645df8eea177a29dc1270a750a361e2828c8c2b176c9cc402f8f0e00ba306c56b241d16be1cf86d6837738dc0dd4251824e18fa103c20704a10b2e3ca82ca8b0715ec39e45639c7e024a26bc3b724810c2e74d830a88d70ed43f843338b0e0cca22cc2c31171105616184d6880b159422943cf8676313a178c2e90809012617480488437027c235420d8e3608320f3c38f110906f60ac8836830b1dd490140a78be21162001c0a70872029c0f385830006029c0f38f5704360bc4175818503aa161c5618ac915a62b4432783ab1a5622d43388ac101aa06f20c2c003014e079c7ab821b030a2a5c5a38b51169e175c368858511122cfc83880d5037a14a43388b4b0ebe12741e78b4285e3159c2b18ac88437061400181e70436075400281ad0a522d2a10dc003014e079c7ab8005035a14a456641bd87b20b1486685128007029c21c80a703ce06f41ee836b0f16000c37d821a837b06f40ea80a7037a079c7ab82eb155e0e9c55e8abf0aca177c2948651155a2ae469583d9058a144c33e8671070222c495941bd85e206f216bc3ef05ad013e236857b0e7a0fbc02741bd837a029c1ee841503cd06f60c28b3b0b5e029c30681e7030a06f42948b36837b0b141c0837d1eae127406a8597054a4c740de460d814e144c2d7c185167a16142d58e331659160e1ee841586d61e2c20a41e7814e10e40f381850a5e2d242c382eb1812029c61b83ab0b06486461483b706d62efc9208c39116a2ff22c1c1e7030a14bc5a481d5159513162c19240875b0e0488442f18872029a0f3c0a70872079a127c6330341079e0f380a7076e0dac9208bbf24320614175852f049e328c6858b9919e631d41d783d5034a14a429c82251a06225440f82d517a6055447c424f830a029c0f38bbf24320edc1b592410a5e142c2e48565075a0e9c2d7824f0bbe0edc1b592411775093e0d284c5074e33d463b86510dea089415a83d1112a207c33081f1118e0bc422d9013049e3fea2d7c50b17162e6c45a8b5a875b0bac0a08c97194a0cec261918283cf14bc1d6860d03ce0e9c053836b04be15940ea8b1d1636177c3288add1a560b1492086710b070e042c143ad8c1a079c1d380a7030a18540d1852f17320eb4444907104be12745cd8b75100a0b541e78b5b102a139c16285ae8c2b061454a460d8c1a07542978529162d079e0c282eb0c2a07540f346158a5e2da224ec36b0d2e055438f85bb093a0f5c6a0807f018a4bfc87b45af8ce2088c2c1c0d52211144e1b59240827719e409d41e78a5e2baa053c5830c2a079c0dd80a706a714bc5ec41e7a7e2029e0ed80a7030a2caa053c1db014d06d61a58b2e814f06142c18615036a029c007883f03d1029e0f381b50b0606142898091014e02742d783530f760664929887f01be03941c3838f0c4e09bc59645138b06061493881e98a5e2cd20f3c615030a076c59941bb823645dc3538047107d06d60ed8583036a19fc08d8615030a0bac2948b8d16d6079c29c81bb0d4e07a45bb889506fa0e04048834b0f5a09bc2898b5d173e1e1c163868a8c1b061430646d787864ada0dac5830c2a06140ed81b50cfe046c353809103760e041be81e7166609bc29c888920e21b5c9378b5c8daf49bc5b1863116a9079e1b181e68cff06149f9460d8a5e14a45ca41b583b6160c0c286150b46183408d86a70f361724053809d0e1e2224838809103b619fc5c88ba5173e09bc0da863116c21c0c10a8b7a8cff19442d590548c1b076c0c286150b461e6c2e4860d17162e6432984c320a918360c2867f0b9216ac291860d20a918562c180b5816a38dc30a46d3828e1e82259d26d096510263448143110e1e1c2048635252a1b5a302c147004d036e0a980da8b0706146ce421586c608541ef80c5004d129e16a834b26d50bde08d857d22f613d437d93de8553193c60e418586be129c17b82a905da061499c87b3211232f46648c1515f642f430244a785ee0aa40c293390f661ae40f08afa85ef0bdc85e80750756160c15482ed2112129c36987770c0a304c5fd8439116a3062302c0751bea068c41d860518a91b4e0f082f6894f306c6608c5d012e183c0f08ccf087232ea17bd0bd00ea0eac2c182a905da06143d9908915fe2b5c5628af7116a2f4c21c8af50ede09ba154c18526720bb415490bd00ea1ecc17b84a70b0a0eac3698c2b17fe22d461e843903c23082369c3cf0b0a068c03a83ab05aa0784369823b044a37d463146d399a631ac21c8e3d19f1129e0d18c3f19f6129c63e42f7959a2c3c56f8df50eaa2c12154cdf5217a01d43698e55113641d417b82d5079e0aa429c8baa855301d40c287b305da41d415481a31bea239a154c771055214e49be843915a11dc65648b010dea10e458946ed844a068c11d46d3a17a01d417b82ed030a1ecc3b88df50346309c66c84a718cd1816112823a85ef0c5c17681850f660fb41d290bd00ea1e0472a86d31136228c0f090750f5a181417b86ec8c0b18145644781869607845698b150d9a2b923bbcdf519611dc66fa8b0a8edf02442154767873e1b4a3aac34b0d99061614b835f0309129e11283cb0475)) (q (ReplayFast.packedGroup 6 0xef42d080e9053206da0f4c14710f5075617b9270825f1f5c06a868d00ee12da068c04901a20baa093c04927da167c06991710c4a13fc9f0855a822b35841be8949015e0452022c2f1008a07544f64061941a076c53840498026049c29a8a25025e01840248927002607a2024c04903aa018409783dd0382004c093853505e207e41288a5714be27b432783b70f1644bc9c981690a12294a128c535002628840308013009204bc0fc825107ba14d43c593930b9228a4261864f20a909460ea85350cae27ac4f984c30c9e4df41d5888911221e2c3d4827b04a107e6097933300c104be00981270a6a28940308535002607e412c83b704fe0b143bd84d7269a1cb41b382c10b9204bc5308a53028213ea097c0610692012429a8013216614d4097427f84b207e4009853500920bc413f8a5714c2297c19d83d5097a28bc9ce852314b109fe0fc80130a6a1014030804904fe291c5408a7f0756177c1428a35120a299213fc25903f2018429a801304fe0bbc5498a51147e121447f860e85df004c29a80490756161c17788b514510bbe29a8a1884ff09640fc80490a6a004c9ce82ef0b0e0bea12cc1f9009207540098535080a01842c3865713fa27cc12c827f13da105c240427f858a193c9be83ab111234ac83886711caa27bc06a83ad2699096617889eb08d222d20fcc04900c214d400982cf0f2a103c8ba836114360d240fc4251a4fa27ba0fcd0b3025f1a1c50e4061802614d402481db143d012629a8013009237d44ff4049809242f403040498026049c29a804904a20d7c27e4049802614d402281f900920964093825109fa0ac400981270a6a04bc13f8a7d0d72112a13fc01306ca0e7c0938535072e16ac2d285a7030a0bec545412f80260bc409391d5025e034c42a855a84a307e40248259273a0b420fcc0130a6a12fc009853504b20b1c022804903f227fc0098535058e0b3415881271432288451280130a6a0bac093855b1c061ae40b5837d04a2457c1d382250a72195440881b683f3004c29a8259058e011402481f913fd094651f8a330ece28c20fcc0130a6a0ac40fc82c7059a0944225827f0afa049c069859f0ab6126409a809109e609bc50f444b950229bc3b38a6484ff14d413f8a5084b309646fa806085f70eac29a82fb0a462a1445a8a4884b30964030c01300c1096685e82590a5e0d7c22542fb8a6a0bea225c0130a6a011417881270a76156c35c813502d6112c8af91d48a77004c29a8045024e034c2ad86b90dc204d412884f3074e287450c8a2b0e86287a297c0130a6a049c28589e703c2148c53845138b923f7a225c5c90b461e6c093853509e6144c37a865111123fbc83882b90895144e5458a771526129c5e9427f8a6a09fc52343658a6a0d94522450d946607844f4450b94e607844fb4259802614d44ff90bd04b1112e225853a89e728fc51c8a33094e28c212cc259002614d425fc35f13fd096625f8259002614d4093850b076e37d4507934d09e5142e25f8259002614d40228df513ca282c5008a03142a1adc37644bf8b5609640098535008a049c02484bf1412282c5008a03142a1adc159822504de1b344638de9047112fe2be81f90ab6380c457837d120241a213fc1270a6a291451689210ba109460938535149629cc51c82510b7e299c11286550566036212cc013273a07a647b8049802614d402481e1143d0126009853513cd011617880751409004e00181e905920ed41b584070712011405882710a2609ac32c8013235614a402441c78af60b241da836b080e0e1c2b28389016209ac32c846d00260962059c19b033e01f408f40458166075400181e905920ed42478439237e12fc02281c70a7a16142858ba510b62e4a0e3c00303d20b241da848f0872144c8df8045016609fc59d81c7111241c49ca850c838f071c2978b8a84ff14bc5cd404583d20dac00182c9076a10e4235848f237e144c2038389043612fc04c83870aca159c03e92a3023e13e437d8819008a09ac31680df04fe2cb22b3c1e90872000c16483b5237e086c1b580b30ace067c0d083310206033c0a980e701220ec40d987cf112a14a46a68b9f0c9e2e321c8d0750f960ec46a681b30c9202447b241f58b3a02c42bd918d0b06223432e83ef03ea462c34a826504a60e44323456587721ee225fc4bf116d14c641d8c67079632ea140c7630a3502ce00180b3059a0a04287c05f2741106e331918d08350d4e287821c850302cc21c8003059a045c6ce40b3800607a416483b501662af40f48003076a0b2414080b380be02b40db80b301ce0a660868287843617a2140c29906a60ba400181e9076a0b248df848f050e0a042c383ab078322d455f428195520a043484287800607a416483b506d6101c1e0848f06a60a1c2358ad715ca4df42c2888920e218c43ae821b15be1c0c2cb919b0a6222a430183308533000c0f4835305d20dac1da82c9237e123c334867f0aca0eac55f86791a5619247b280b115690a1633c82d5034a444414c828520e519fe1648565153e2aa414080b1100a3d948d4889a8cd3000c0f482c9076a0dac203838b091e0d4c143846b15ae2b9456d8565075602c47b286490a5e1d4c56e888920e2124c3188ade86a72abc00181e905920dac1da8407070e1ee414380490a462ada143c0030cd207a634581e90006) (ReplayFast.packedGroup 6 0x422466042bb96e2327c87d867718a508ee02481d30429025e0d183a1211e32bc0e98ba5211243ec33d93c5199e320c68082d50566089404b8655214507c6024821504760aec0e9877d05720f240d183a10ae6194424b909911221fd48ab82c103e20aa463590fb166d0b065b58c9921f619dc62642bb83a616243be83c90ae6194484c888920e24c3c3af867122ae170c42380d516a60aa45ac423ba11e08ec654877903a62e7c84490fb0cf6331c63d875519f108ee0e9859122ae16dc3378773211e0aec11d90fb172248e45cc423b8ef2423c11d8b6118de42241918c5a84771de41e481a3044a08ec17742bba11e2dbc844867b19120c8c64e4215a11e2afc1e4821516422bb415c877d0ca20aec551908921f62bec56f822501b10aee8478b210ca21df41d087df15be445c06a85610df908561d0858922ae0b0410a82bb05cd0b0688b85610b6e1dcc8ab83a1211e0b0417480d5108e19c4923889b20ea23ac55a42e9a22e15842ef8aac8583455c58986550a7234ac44486710fa241c44238e59017614140e242bba11243ec1744215a11e2a9c84490fb0575012610a8049058216448ab866f03a60bac6058c2b18662d2c47581090de6422444782fd18290bae3308b368583423c61e86612005012617582150746423c02482c105e215cc3c181d316a2422487d867b278a306c60286c706960adc8f242f1842a012433081d316790b0660881d30cc22dc2024c2eb042a0124030c419222d01268ab877d0b120f241d1804903a62d1c45a85d7167e0b04444404985e20e8c2c4877d03a60bcc25d91170ac201245ac8061171501263be85890746068c32788b50bae2d6c449810909921eac0d9804923d50bce5b388b516a60bc6161911701aa1f3442380ef00fa2182175c2eb0cc2423c5da42efa11e2fa2175c215211e419210ac21505d6198456642eb8cf643ec84482bb21f60ba43308ad285d316243be82e9073e0bac47588b511124c8456b42eb8efa2bdc31f8ada85d32ba42e28ad48577423c5948af117a62b8c3bc83750ecd085610a870715460aec8ab8b0e85772c8c2c6908f16421df488b85610c9e22d469582bb15bd085610a8aa915360e7c8ab8589211e2a9c173ca9f0efa0f2447588b511122a64160d07105761d7a10ad1570b16423c16082e7156a423c10a87830ef22ca210ac56f073e085432780d5108e10dc55f4215a11e2ca456882c307c62f4c10d863301aa445c05480ef0f9a0d1410a42e7a11e162c16082e716262c5456d877d272a226c83a90fd09762c32173d08f0b160b04556839f0b160f048478abc85832bcc5788ae90ef20e9445a856f0c9e2b5469582bb8ce247da154c8930f5622443fa82b90742025c1bd81b305e60dda153c7790e850a6609e8262851f0b3403280f085032e640e98b1a84f7000c60690fd186909460018c0d0bc630d2123c00317b9078e0018b3883c3166414041df894a39620edc77907ed076644d9075024f20a487e937d19bd03460018bd117ee0c8c5f340b7a6461d42030c4a51a6501760018bd0809315ac379847b08fa1ef42f540458ca20aa2009c0031a0e342445a8cf080230a3c001c5ad002207840ed81e30026012400183c9008a279402e882320e2108c273405d8022078402281e30026076c4f2852913ee21d44f580d113da4a340ec89ef0b5a01241f685570b5e143415b82a713f501162d680490d3a16b40248d61070a252429480130022078c0ed8060800714a42d68049002600440f181db03c2000c4fe8a15151a016c4a482bb251a29840818a8714da20bc306401180ba0114009801103be06bc2d685a3083e049c43a850a808b011402ecdf5002600440d785da808b004c00881df035e011417885ad00920ec40d185a3083e06a4093850b251a091c1538a3300ba222405b4247802600440ef81af008a168c20f85ad024e06a45228247009209ec402889b20ea02de87e80b6848f004c00881df035e000c25189128023004c00888f70022004c29a89f08023004400985ad0092069c29482470a6a02da123c0130b5a01246b083851292168c26c82471af5004e2d6801284670df40e540d18b5a004c06882f083eb02c421041d986a2246208ac69909c502de539849314e101d615d8114809f124c0d5839907de0ffa001c0b7009e000c2d685a300260b9c024404f809e07645e4807483b316b4009804f03b2076c0f18a0483b316b4009804f00062d940ec8a54816f013c26e409b8e8a167405b404f86be013c0018d9c809f0d7c02781db03c616b4024801312921d142948061848e283a027c5ad0092013c03080158e2e16640d387450996191428b846f08e222a400a809b0c4a4ec440440618b5a0124259804f0e2e16642d6804900260ba4030857f015e069c2018233219e20248b093b080c3013c2d680490afe1d1418d404f86be16b402480af00c216740fa84b3009d01862d68013000601840ec8251170501869e080608467433c30383da80bb291414c8a628007487c8ae8df50f16000a008c5ad0581000e2d6800305d60f743a2859d245249f402e868f0466069c1db8011073648c44048048846716b400185da80230edc410823317ca00440db42c1a432012214cc22511150a166fa861484ff358420f427b9056077c0f18b0884b30dfc30542518a462e020fcc05f015a)))) (q (q (q (ReplayFast.packedGroup 6 0x54c0c9814900ca03ac07840b7816e03ae1b4800c816f02dc07780cf01d60a3c269842701e202b400f819927c6044421d88dc81d702dc00f821b01e203bc05480ad019e009c21380eb0fd20664088c4d3022216040bd40eb816e03bc07880a90436033c01387c300aa04ca05bc597003e086c03e807f017a0fd447884d324a623649f1851b001a0dfc172843b013203ac28d872909f202da075c1cf099902ce10d807f0f76066c10d80bd00fe1eec00f805f0166160407584d300fa109c22893e305121fa42af84a90db61cac36c40eb803e086c03f87bb016610bc05e84d30a3602de1bb823b06f60e342ac864f084a1bcc81290270dce4e3a02ac3572335007e10d80b101d601f403f80bd003e172c2ec82e5016e01543dd92530816114202ac46d043603ac05e801f09aa1d1c058860b256a106c02a80b70abe01f4172801d0bb2174c05a843122a60a641da86cf080d02de05e84d50b9601fc2a190cf238e044437b84f6803f182c058801f0cca47bc05b401f81d601fc02a860b016202d42e3801f219e0d1c8e381ad038e0a6207ac37f263100760c9801c803f086c23680eb00fe151407a80b10c1601542e38205016a0a641da826b06d6007a07ac43b0a42188c98d40eb8c160a9a05bc0b1256a094c33280b1086e128202ac60b016203c410d80b10c1603b406780d501d60ee495a80b505da11b403f80bd0836121c20888f10c92015419491ed093e3b642a28561274a051c07a9309061e095c378832111860f743b980b686430c841f54329843602c430580ed019e01fc208856480ab086c05e80b10c1603b495a84af065215ec26790cf068e0152194c21b0162182c07680cf017a23c41a2886701aa03ac243864900fe104420d83b9016a0bb4236851f093e15142b093a5028e03d418786f10e821dcc1018247091e02de1948525073213ec05b84e28653132426184a7067612dc1d88328816f0ec405b40eb8436047408780bd050e03aa307c3a523c9182e17680b505921b2a303c215048d180e03e80bd11e22182243c0b10942463421bcf910a810c861dc848704ca0b7c1b487fa85cf01f487f4001863e1b8c190870b000222043d8913c81170b9c0458a5f0c062dbc0ee8df51929022e04582e785ce2bc2045c437192a180c5b781af2672022a301c2e715e2074c64a8437a2c610da2f4c3890bb74da4159400380064b3a2e8c0030ec11716001863a8b7f000c3ce400d80060032229c00308a516f600187148273000c09c45ad80064c422d5c0030b79169e00193908b4b000c9c145a38006220a2d0c00326ed167e0018cfc8b3b000c99a458b80064ac22c3c003255516160018cc48b07000c508457f800628ea2b8c0031801159e0018b5e8a7b000c526453b8006316229ac00315f914be0018c868a53000c65f4523800632da286c0031999142e0018cf08a13000c5cb44fd80062a0a27dc003198513ce0018cdc89cf000c63944e38006342226ec003187513260018b9c8987000c58f44bf800633da25ec00319c512de0018d0c894f000c68744a580062a92251c003171d12660018b78892f000c5b6449380062e12242c003174112060018a7488fb000c66a447b8006303223cc003193511c60018a5c88df000c65044698006329a225c003192510de0018caa8857000c5444429800629a2211c0031521108600189f88833000c60b441780062d32204c003185910160018c2287df000c61a43e38006289a1edc00317e10f560018bbc8793000c5d943c180062c1a1d6c003164d0e9e0018b108737000c577439980062c621cbc00317ed0e360018bec86f7000c5f3437780062fd21bac00318d90d960018ae08677000c63c431b800631fa17ec00318c90bee0018b2485ef000c66542f3800633aa178c00317450bbe0018cfe85d7000c64042e98006310a173c003246a32aa160cb0903ae2a9a114c2292526427a15dc7470e9200da159c37d1ec10a9e05880f08533091c0a5c0030116025c6ac408b86be025c045869f0f361a140a582028487000c61d8c01261e310a11ec003173a2e8c9878b5e840708540f8414b80061a7c006814b05da045c85e864f0b923fbc15c87a68117000c04b823d0406000c04b823d0486000c0458097047a4e441538b1f154a000c3c3833d24fa42ec30c8acf15fa2b84381834b05310a9e001808b0f0e08f404b800d054e0cf42ce868909661b7436d84090c6a19b42dc870885530acc91942a78006025c15382a903a62e5a154d239067a351a153c097096621e211ec35f0117025c045823d0297000c1d2800d05da045c85e908919ee33fc64d8c2d18da0a9c65f408b8006025c09284790b02003411e81a90b3e156c0698e03022e10ac0a2814b065a0e34045855f274e12d211ec0970d9507c60018aba824b000c0f88097047a0494101423d80060bb45f3412580061f64001800d0ef20aa415d82d70af6008436984cf022213dc21486f7047a049439980b3026a2fc42538bd08577000c58881d3171d0aa6001824283e3000c04b81f1042a42249bb8571074600342ad8117217a04d4988823b17ee000c3bc82a90caa1e748f242a9800630ec2538c168477000c5e342158006353a0f8c0031576025e4248049042a07c404b823b055219ec59e42a98f06426444a87ad11221fd4328857305720aec15485af1726) (ReplayFast.packedGroup 6 0x149c58640cf80c2038c07282c9001a033c02c80db8772086c86b81b7057a01ac3e640cf806e0f8a030c037059201842299157016241ac087406180c216dc3c48061222e16dc8ab80db059a0b0c0678737027e35c48a981fd1f11033e03085910cde036c8ab821d0265018603082c900b1018603080db043602b415e80cf01d1018606d83b9234217842fb80db00c2047c182825d2319047e08f83b9006e1bfc18982db218a05a42ae907a823f0ee470180d3070e03a437f92a680c317842fb80db006e0b240968061043a455c058810f9c32107a030c3b9043600dc16682c30592049c054811f06be084c0c8831300c2043c39a868508bd04b62fb80370592096c7c8812781d2034c08fc41f098e04ca087c35d0e660c4c1c382dd1c064d046b38165087a233a06dc037059200348e085910cde04b42fb836d0d7220c2059c45300b3091c024c1dd03e100de02c82cd05922f7c009803700c2012402c82cd20c9012602c82cd0026470455e4037806e016400991c1059a2af40a79064806f0b0c15882c9059a00dc024805900264704180814b2672022c34b906515c62f4c9c68b1a80b3004c024803705860b2415891c10b6e445c10d805901662acc3b9915701b6222444890710f8e047c260810f0c9e18bc0998bd90c264ea40d88674823f1dcc62f92490f12336206dc3b10e3a036c41440b380b2445c2db821b2382012401b82c30562074c1e385610ee6455c08f8adb161a02cc9248789162902ce1d2889b114641d43d690fd22422ba41a480b2823f0e94260864f0e3a479444883490f52068436086130c5e04ca02cd1c102422a5415882c9024216dc59882c3023e1e2488b854b0a9215142db87730436455c8e0803700b2025c06dc369016706840cf855d0c9501660248b8b05862d6410d803705920ac406d869707d62dcc9c68b670772087405988f100b20e4a08fc3a309821e2459e81851659043e260864f04a503f62c582fd07a2124a07dcd7f1665012602485750025012688b8012806f10dc00980e301ca01fc03e85b708a2235405e8037023e15d426784f709ea1ccc37d819b04ea03f4883403781ca038c009843700fe0b3416181470026038c072845111aa02f421d810f086e017c16682c305920ac488380370d02052c02480fb07560ec457340fb81f614946708c6104fa337a07dcce518c6339c07cc4c103090126668852519a500de03f80e50026441c21780e308a2235405e843b01ee226407c80fb021e06ac2db84370602017c16682c305920ac411a83eb040e049c024848d0b1e146c38183570e4a1c4438d8609006e211c9758671073a06d43ad8b3d04c2074c58a426183a616d459441b59136228c83a87ad07f6098447581b516ce074c57441b58b5e06d40e98ab084c3022c87e8280824f0394071801308a2235405e843b01f206ac07b889905860b2421b83eb040e01fc883842f01f6043c2db830100fa0b342988be104c2163c28d870306ae1c94388871b0c1200dc42392eb0ce20e743ad889b20ea049c414871d011510ee071801300fa039421d819b00fe114446a87bb04c111462a3866a888319e45dc443b8b6e01f4396819304aa09863e48861108d09564289116828f47b4868862d108d03f613082550602001407180e500fe0b0c16481470a8e152c46a80bd001203f20a3c26104aa0c04002801301c6039416182c9228a16c42a7855311aa02f407ec14701fa4f9a21bc84900250c068fc8012845708ac04f90d508ee2342145c1d708a507f68b292e325d207f41458300884f497c20dc05b08a50ca61948405056e15c2205c40503ba15fa1eec3b30c390f3e15b836503ba14f2194c2b505720bf2090c69f065204821c8c2b5079104866fa86b91c060d7c009855b05da0a5c99c838706fa1a143cd85a30b920a6409083690721048608e8901024210bc762845d20690e469a981a086a7435405e43478e624f4a194d33900c10c8632883af07860ae41a791e486370774555430f81be093a17dd313102e46ba17bc2c507a90b961d78753213215ac1cc42958f160e5a147c1ab0f460a5406242898bfa0c3212bc3670021094e83b8d4c843f171c22b42058d8e194432a8d00839f194456441c78c9e19445a341ad917e2e420bdcad10caa2c4a08bc78b0021044629d8107079d034601e803b033902de1ed80d1079102662d18512803f091c1e482b906ed004e009801f0a1e045c365401f803e026400683530166110471f80130d9502ce05493e88133017c009807f08821b2a009c0130b2e0b241da80b7080e0e2410d80990336067c03e82f5016502663dd807f0152087c0d0401385920ed405b840707ba143c9208df5003e10e400984a5090a159c26482f106de128a009c43905920ed405b840707ba143c920846b003e0ccc00982f70a52143429a89150a75004e16483b5016e101c1ee83330872103c3b9850f2482007c0bd8397035a396444d907502220b2420787731cb2226c1da84070712026429284390592004c1d881f080274af483a83b5080e0f7420787730ea2004c37884f902060e4417d88b5074d06b638284c3097e245425b417b85d60cec382836506360dd4175802b0bad03ae1b48298816f02dc075836906d6143c14c41538d4a1ac435686bb20b5052625284850bae128a088c4c3097e175c25b40b7816e)) (q (ReplayFast.packedGroup 6 0x139c71b8374811b0ecc1ac407b8b7a11f2036c3bb0556190c0d4807b0e8a465c41a83e900da214c0b592a5011901ee15580b300b601ec2918529083214342d0856f0caa1de42cf91e480f70aac059859f00f502ce1d283af080901ee321805b055640cc0d7807b031202cc23e81db05dd02ce321805b055640cc0d7807b031202cc0b68d7a816706440598404832315bc2d091e507ee19541744189897a12fc26e86c5094e0e941a785a10caa496a036d19700da20d20c2c3cb046e155a0b2c3e704d2083a00ec07d0039023e59d8bf903be2fba015c2c5011e00aa0aec2bb0421023e3cb889680570b141b982c50a7e11cc0ae808f0e0607c41e48377072e0ec42b98df50ca21dd43a9802b03c5057638c808e82b33f943518fe6811f0d8404740ff840245cc01f80f0811f0b1426282c5081e0b14047815907be2f34920837f07060e1419f83410546057411780ff02ca0a120bac49703a20e6a0b2c3fd018a02f407340ff81da02ac07f857708da21ca0aec79702b9057e0af86510c9e2eb20afcbe90caa2ed20aec3df058a49041da839d0ee619c45e687950b464af46fa81e30d3634ac1cb415987be4712047c29d011d051601882d082433ccc0ba8f028003185c0004111869e0d442974105889613cc083852281b3041c29a40a98a7a0444273401780ea003400b40759bea091c321804926720f8a013c6510eea1c043a9401781a64ce42cd81c9115e03b40af85f2801337d40048027080a005c03a80a90782016c32186b906be11f425e852301670c8c17940a980ea009c6fa8009080a0ebc85e82fd06524264444835f0d720bcc200852280eb37d434f87fe804f1e0c0138075015202cc84c81dd111241c4090842b261e0d7c21140b3815206bc0138783217a002434f835f02ca07742d182ed0afd02a634f80091bea42f419480170f0601d41e286b90152194401383a50166130c29a835f075a0fdc200834f111210844b282e48167005c02d9033016615ac2b7850a8167005c065807b0d3e00246fa90bd06521e0c03a83c50d7202a43288027074a1d4c19088890b0a41c4987835f0a1902a61d28aab0832032c02d807b0b4610241a781f680f7106c21040758f06005c00490bd0ae201d41b280cb00b614f41ba856f064201e635c853a80eb42f40ee81210a79009e03a8027002e190c3c181dd251a14d4190856b257a013c1cc4075804e194400b814f0c861e0c1d28df5217a002419484210a7a068c2b99099078a08948f28889102a1fdc946842908020c6421181eb0519009e00b814f001215fc00b80090c860c6a00bcdf5217a0024194869f002e01e401380750afe15c4202847b078a0d440ee825100f62aaa03acdf50d3e005c03c90bd075e194403a82fd0896089405483c103463534444888b251a148a054cdf500ea112c059869f002e01e49468523020e13cc03dc0d300f501d60598651004e37d434f801700f242f4004832901524a3406c852f064215ac2b7846f00ea11e206cd28d0b0e0ebc1a8806723ca178c2b784e700ea0dd2059c651004e37d434f801700f242f40048329090214f4238928d078a089406c8428804f4ce400bc01706be009a054c65103ba0d941cd835100cf0f1411284ef0aad009e0068df5217a0024194869f0f361a14176869d07f23fbc328840b1555005e0068df5217a0024194869f0b46172400b879b0d0a3fba00bc69f1bea42f400483290b461724013800d03063c0400b803d03123a7a013cdf508a60a5c14c4009801206ac0de92bd1bea1a7c1af8685006242f40098453036211f422583c10bae0eac08288930f5606cc701809101a60df41c485db01cd0026004821b01a600c4701855b071205640af81911ba60b62004cdf5217a06ac1af81bd00ce009c04f80a90ab600240ae858708a60f3c0ee81850369019e17e847d05e612f41b783c0804f06f46fa869f0356156c1dc8067039a009c0a280b2839b0ee4018883303f6236c1354067877203dc013800f023a164a013c03101ae08ac0738067004d06f605691d50062034c2ad804d01cd06d695e8783074a479432781dd074d06c60ee8783074a4af41b283a707360adc1e2864f06a247920d5c0b10062245a0c2c34f0a6905961218bf31555051e01890a8828716349ca412d9e6a05f475140cf819e2a7c0ee8b7e824f062c0bc8f38823f15147b64037a64a0ee405681b702260a1c01b410f81c61f342e7814281b7130416081dd03a22e1a067c1d7023d01860eb84a2806f036c0744031806e0b3416182c900c2039407180cf238216448ab8451108e19bc229810f00620c542ad8e03039a18b41c48273007e06f40938bdb0a4e2c0c66f8c6106de3382093ccd10a4e334a018c0cf222e0b24087803722ae114c03085910cde038c42387c908a216dc8e0803116fe047e0e88b00806300dc16491c10ac2152c2a4845301c6039416682c30062074459840318ee62c0c5848ad9153a00c4444907124921e2458540319612193c312806b0ee61c749be874d073a2b9c3c4862d232645940f3843300620fac1ae818b09b63fea087c0cf238200dc164883100c2038c06788470b6e1dcc88b8561006e455c22985910cde11448e080e5059a0b0c15886b9062a156c70181cd0c5a4f141c48273007e06f40ee810f0316047c2938ab6823f1a9c590410f961e) (ReplayFast.packedGroup 6 0xddc0e084d900ca167c365837b247e02442608425091506fe01883c8832b01640a58157001a00c417b82cf06ee00240a481f7079205ac2b585df05dd05ae2b485df072d056e3fa88910a7105261bb80930292128c25284170cbe224202cc16b06ee06540ad83e3059e01620dcc1d30acd06560068f1d02d60ddc16782ed0d9505ae018816b0ca20f22029c65100a505ae0b58157029600c40ad8193001a06542b58753111241c400482ff032f078c9248396832b09dc34f814482d70bdc121815b80b600320a5c00d0062052c00a815b05ee0b3c1bb803512ca003481982cf02d5064e1d883af155505ae1bb80090c29056e0a5800d0062056c0b58017032905ae0ad84f309fa005c0b5415b86d225940cb814f02b5052e0068031037e06e40a583770012064c1bb8009032906e600682ff05ee00341b383b302960ddc00481570062167401a90330dfe25942d381b903e60c3416981c905d2083c1d641c983c6169c1998053075e38f201ac00907de142427183af1246177c2859219006906e60dc8aab094a0eb43ee87f3249106e611880528297003401882cf0296072435c81b88393003481985630246064a0a5c00d029640cc1c6414b806200340a581bf92ca0e320a5c031001a0b3c0dc81bb0562055c01882cf0166167c0df8787029607220dfc1bf039310a40ee8534837f0ac40ab8031059e02cc2cf8dd70297052c21581dd0985052e1fb814b075906ee1678246837306e40dd84f2837306e40ddc965083d06e628481d30731056e1cc84f303a614220abc15b03d60034167815706be1b2c1b4923f01ca4f420c9c19309f906560069033083d064e279816b83ae14220adc1eb059e055c0f587731bae12cc132415789d207aa0a5c1dd0845048e1f083711236150c0e5907d02ae038409141098176090206bc36b0039025e2c8852a803b017c847836302b600741b4814b012e035c0ca83490b6e047c3b9873302d62474084416b99da33940458b870d0e32e2084c4f102122f045e5860d17b1056e424805e8297017c0c985b70e5a0952080c1d303d9007602f81950af241a41bf8845013a047c00e40d780be064c0ca859503960e1c44c807f01ae047c080405f86c6017a094c4f90996088405f405f86d6091c1b4805f01464ce4365405f86d2003402e836b048e0f0c11d839f0ba2064c0ca805f12920f241bd8655025215142a6906903720df41c082330122037c0f18627034a0aa41ea4129832a04a40db837f070247c400e412986d208ec02f83c9032a25241bd865503aa0e342f588910fea00341b582470122037c04e9269003a0f541c3838f0c4d045e108822a812737d40494111a666045a082c3bb0959028e1f6814a805b1b0c016409b80621502007c00f014501d601886e880cf0ebc113401b803604a200ac84900290196059858b04c222543d6801f07f5014608881da802b49ac0338013002900d62b585730731005603283a504d2000c01a8075092e160c2b3835100a21c841bb81eb056e077489085e3094a20942849075002a23ac251405184d201d42c18035092e019403385990e2e1264028877303ba041c25285090afa463c45490c3037d014603a8269093201942c18035092e019c0068599055a0e2c93681eb03ba041c2528509015a15f4265801500a20aca03ac26900ca019c12f828b0136107a032c067006a00342cc825f0e2e49b40f58013090201d446b80650a6613ca032d18f099622a40ad851700ca12c4076407584be120401a82690e2e04142e0841e80cf09a401a825f00ea1a042d680fd042a096c1d2806702d615c40dd91e50ca20722033c067037749b40f54067806a085412d825f04d201d434080fd0b5a06ec11d825f0d0200d42d68066837709440dd820680cf019c0e4407580ea09a600488a706ed00d6936803484b716fc1e44035806a0da4424825f06ee002412d83bb04fe09960c4845284c30ddc47581eb0b4617bc285425b84be212401a83690259085612f8246825b06a41bb4035909200d41bb8009025a01d612f825c806b01d43c38035055a096c973412d84be21240968246841f0ec42ff9098825b21244a58215032e07c208cc20f025901d608c884904be01d412ec18907c50466424825d0f0e0ddc12f8119048509769618717006a0ab41c3837d04ca4efc39d425b89c210b2129c789027d093e5eb923501f5093655f8d2b1529090e00486ca83d707ac1bb42378a06140479842359e5a14147ec41ad886a114a0acc1c70359054e0a986b1046a0562118c2310fb908d635886a90d5e3faa043c0870bed04265ec8ab302122f02117c1a10bee114a115d011200e1ab47df418d831a232a107c18d041d087612780f0842308741088fbc843b1aec355900a842701f489c42118d523f0a107c17f1d0d081e1f68d46840318ac34041fd82d204e47a741eb83d61e0c12341fb8026107a0f5c1eb0d3e1dcc0fd824d002107ee0f581f785fe00320f5c775072d079e1ae82170621077e0d583e283b710a41a5847080cf194403340938126159c17b83d90911024e20b809309320ad48198509075e15ac01382ff05e1024e8198509012614cc2c141cd9c4a114a0e4d26d06ed04961f693390f6604920dac3251f3906c62a285b28357091c1a8823a8353002420f4189848e05b60eb81e282d715cc1b2856b0ade))) (q (q (ReplayFast.packedGroup 6 0x18c03480cb11a601b2034c00903020dda031c1bd002e0a5c6b084531bea42f4031825b00120ddc6fa86b900d9018e0d5803b86f60f241ea844d0d99005e6fa8246800b005c03584b1012e00ec00280d70101001600b8877010a12c42548097007601ac433861b057e3ff404687730d9200143988063010605dc87f82a101020d5c6a082010cfa031403440638d92018c1ff80c124220284055872b10a21eec07b885f06220362046c00d0b6e103c74881e5048d02167b88455000d020e0418fb108aa3ea2041c4ff001a023402a8357017a39ac04180010c2e3bcc0428fec812f00340764017802e1154224901e80f70034258807080ef003407840718db2054c1bb4065835a079c227901e80b33b8476d8eed00023bba024c37d22310116022880d1d59011622e886880870354089401d875e248a006c00d222e003491a8575003a073c02480318a66073200ec00d22ae114c00e8059001a16dc3b98451008601ec0248031211e0d8c0a283bf008a019407180c7019a0cc40ed406587be03a428380bd000a0a3a022c00d01ca12ec0ed404380f600340e7804900620ac431785b70ee61b540a283df00ca0384072846506c61cac34b8291033e08bc06283bf0b92028c0218131008a19bc15f855106720abc3388bdf1662196c5f04065809200342db86d5028a0f7c00684510b6e0d8c3958291018a3554071835280b30074229805900fa0394071800d0062047c2288065017a192c0f4406586b60b6c86a850707120e049a9818f1b5d0166229801d001a109c1ad800d033e0544117864b08a2025c1ad819f045e04740aa8077001a00c402c84310b22019431480c90c0a0d0a02cc07100b102e60d981d30ada2cd200ec16f0172003422984c7001a01248478145003a4604099905f1aa905be05c8453001a16dc0e780d702de1cdc09984bb085d05be0b7887d03271cdc099410f821e3ac422d8ebe821f1174233902a8173114c05c807b001a423c00a8049028a46048bf85b708a215242b0877303da08bc08786130e6203548da8671006217240e78049001a057c12781f3039e01240188b3117c2064c69541f3874a09340e98b35167613045e141ed801a1144024803101c6039403f807d0a0e211c05e87bb05360a4c0f9819a821f08bc30981328173114c0e78031021e03940cf807b0171043e08781ec83e70bd41df87e2821f0034087911683db114c024800d211e05140e7819f045e05bc07b889f01d1079e0d6902a80cb03a403281fe82f705640e9817a83b7067c117813301ee21ba0e7c1cf03b61e4c00641db8b6e00320e7c049217a05120bdc17b1556194c0e74045809200c40228c250ca219545f441d58a86151440041cd966a072e0e881d71605008e82f802301e1021e06f80868393012482141bf83d606fc1bb41c184b6091a0dfc5a30b920ca47f7412d825a07040df41c78bae22443fa80130cee10120e0d1f50e320d8c3b641bf825a005414c412d8eae052409681f103ba06fc249412d853e04b20dfc1d1090106ee2e485a31fdd06be13b82f7082506b622d8445208105d60d78174832f05c40cac1af0c2905d6004817503a20652013c2b5004d065600481e283234864056877e82eb14d409b84a481b30ddc1f1817501b20e640e88009166905d6004817481b307ac06c81eb06ee07440048107093105b62ec876925d5059e7e98fdb088e3a820abc1ad07c5052e8ab8452829328ac1f187890399048e11282b50c21044e1be87c480a30144291834d0895029e16f86f90971023e047808a8127103c1a390a680af015c7468463000d02360c5845280af023402b8f5e811b001c3f38da108aa11847ae897b1ec501ee91a800c8067089433c9247113641d485781a507a60ebc2ef82450fba204c3ac874f0ad600cc37280a680cb1894258843100b3271c0744049a2c6003200bd03b088a4092006c00d002e01242b1830b04060192024c05908a6019400b800d02da048c024406580620f2401880590376168c1bb8009001a005c0a581570ad60ebc3a988910fea01942b1808d04ee485403d81490bbe1774177867707590236006801700ca158c01880590376168c0ab814b0ad60ebc3a988930f5622443fa85c905620bdc17e807b078206cc124810303e64be40f34065806201640dd85a302ae052c2b583af0ea622443fa85c9057e0ddc006801705b60ac403282f705fa06a41ef83bb233e0d7410b84ec80cb06ec1bb80090c2a06ec1bb8009001a00c4032809309250196006803100b206ec2d18157029615ac1d7875311221fd41bb87dd03e609dc229888920e2002400b85df028a0234089852700ca00540cb406582ce1c64253401780b2055c00680310562065403280b3002e11f420284930caa14e485e800911220bf41bb87f5044a092c03d80cb00d9005e03281e3002e065402c8157001a00c42cf814f06be02da00bc031032a0194059814b0ad601640ab82b1037e0ddc16385870c1e07040e3865508324ab40c8801709b9071e02c837a8383128c20b86cd0acd06fe00481c70b16183a032c1bf00ca065402c814b02ae00341588247038207242cf837b04de024491f86ca83930ebc2b5822507a206943669121101e208c378881505a60a2c0e08369226e21e2032c065058e0f52032c195048e06540188059037e052c0ab800d0742) (ReplayFast.packedGroup 6 0xddc00480190722010c3c580750792078c1ea8397076215cc11f80951a5501d60f8809b005e07ac004807503c602ae1cb80951351026e001907f005e4a641bb40838c9204ba021c00d233200240ca4019805e010c001907f025e000c83f800d00ae00e40f88001005e07ac1bb80091fde3e64398872b0f163fb473583c903c60e5c2f886e30c2e0c7c1d885731a56177c339801880730004017800d24320edc2d185c9269a00e41a4840f09ae1cac73580751f320c7c02e4075805e0ddc1c883d4807300bc00092190b92168c1bb8039072201d439b877b07a901d626b83d4807300bc0f5800d1fde1cdc7e04001805e07ac0018039008e01d43a58017002a000203ac59f0b5a01fc03e923f013a047201cc0090d9600e403a8402800301d4017801f000101d601780438bea087c31b4001800641fc006805710ce04bc01781eb001a3fbc7cc8e6b1fae1cdc3988fc11fda14040004039862e000c83f800d005e007c02b81eb0b46172406580bf1fde17347e887370e6200e47e08fed03563e12012c00902d204e401781eb001a037439b818d1e55000e0218003005e1cdc12b40038106010c0178009001a1cdc00181bf0d96003401240038086020c001803b0bea0ef4056809b00e9000e0068003077a02b40b9809b9f1e06da001c349001a0a9c0f8802f06ee002404d800310f2030415b80cc813707c401781eb06ee0bf423e81c70351020e0068e170d3600240f1804301060d24317802f03d60ddc1cb8095248e226c83a87370136196c6a681f10ef603da04dc02f06ee193c09780ff06f5020e1a4862f005e07ac1bb8009001a19242fa81e301060e5c04a865b248e226c83a8d4d03e202ac20e80f7253e190492c4095801a0e52041c5f501062edc24d4083805e003410f86ef02c9010e041800d0086099c0784043810617d40178009001a010c04a85c9004a1b2a04ac0090d9601d6017841d045a01d2021c02f001a010c1da801303220542021c00d081e020c324804281070024006808303c604bc04a840f0136010e1e480430529026e04d8108808700240f1858d005e07ac1bb800d075e04ec1ea804324810256041812f048e02543988247025e002400686cb01ca49ec0d0823b02360e34379901307e63fb204ac02f03d6003404a412f805e0ddc327865106f6026c1e44083801a020c09785fb13ba08ba097c00903c6042407281f90d95042600680131eca114c05681d103e103fe006808381e202c47364079801a03ba017c02f002604d201dc00903f500be01781090106005c1ae82db001203949aa86ca805f04d4097802f0212091c00481e3089a005c0d28079079208ec1ea81c1001a1a0414c80b501fe0dec01d8057047209ba09ac0e502134ccc0b78439001200340f183e3021204d409b890700b904264e483970012078c105805d034a04bc1ea843907c605bc3ca800d02aa1b7431a86db028a08ec0f882cb24320f244de83350fa604240e2416f8872055c0b1c52d07b505563388155041648841a483670012078c02e83970ba21a841ed4155825e00340aa83d7066e0d8438f837f04b20cfc0b1884082ab05540b7863d0f2a00340c0878d06ce207433683070c02238a0c0c43908a605bc361863d025e1e54004800d030219b42fe840f06921ce438181e300ba0f241ea823b034a04dc13140d1801a10f425880ef01a202020c0c43908a60b2c0a7416f88720554229814f0f2a003436f863509560e1c20784cd0e6a13444884155a43210e40a8c3e3029f07c40a2c009032d04be1718145014204ba0a2c02b01c9017e0cd805f033104c636982d6824b00343f640618012018208ec36908224d5207bc00d0f36007c1de80ad20d602ac114901681d3002420f4017802e03961f1800903110376004800d027224a2066c56f06ee07ac3534017802e004c066844d016d005e00b80cd816a011e0f880090c0d005e00b801305c60024123803b0d961e442d64017802600343cd80cb03d60ddc009800d008e0ca47f1801708923f6a023c1eb0b2e004c06a9171003e005e0068fe308c249cc06640099bea011c009804706be113435c83c90012053c17680b68013005c023835f089a42f41ea82470d7201740f881a3001208ec2d6812501ba0612023c247002e07c40ee83e280830034020804680f303941e383c5078601e4717920d093103962d586b90b41038e05d83a903460b549b587051caa0cac44d820906f241d415290990ae103860ce8be522bd0376379838c819b3f8c22a8fd2814302840aa81d5222d031e7e884551fbd028634b800d018e028434083df0b51028600980150b2e0e3c17080bd08ea03248f880a1096a032c9058d190b75032e0f5879b003e06ea063c00d07ae1a5c06b840706fe16a2062c463089211547554047808e03c203cc0790acd03060dc82fc815702b41de841508b2110c0db40a3871a10941bd408d86ea10942734085810a115422d8fdc810b3f342308fce810700bc19e800d0f0e186496f808323fe0e1c1be872f0e4e4d0a017c08d010a00540068787005e084c2758430812f075c59a85270991021604686eb01090236956808d2666107a046c01508720a62042d2ad04b9020e00680dc80db1e2c3c485c480d301a4396806280d33eec2818f2a80c708dc11a40178d061d9400b81bd217a096c00483771bea)) (q (ReplayFast.packedGroup 6 0x70c2e480708037006c00ec00f048d006e001814f079200bc0069219076e168c2e4934d0036007427282ea803b00bc0f583750a72222483880030012159c29d856f075e05c40008377001a34ac1918e5906761c0c2e0808d01521efc7e886ab2055006e006802f243217242d183c903d60ddc15a8fef0f16007c00d803305dd006e00f800d005e48642d181eb0b920ddc1e482b51fde1e2c1db934d00360074286401f8012078a00dc00d005e48642d181eb0b920ddc1e482b51fde1e2c1db934d000605c4004815b026e3cbc8c3801b206605ac01a401b805e0ddc15a8225000605c407080911025004e17f8110801f00240f181d70007000401781eb06ee003400780130902006c001857f057205243ab879b1fe23fa43548fe28007004c229906b0005006e0098453000641ac3388013001e12041d2800308a602bc0048583005e07ac1bb857f0ca20524695856b029a13f2009c003016a00040178377001a006c00985c902a5006e009802f0b92168c338800f001a006c00f8fc1001e00bc0f58377048e0dec1f885b4803f00bc0048349048e078c1bd83c70199006e017801f001f000c017800d24320edc229800f1eae004c2d185c906d62f341c4801b021a0004217810f00ca01f405e807b0e19006e1db800d091e003c0ce809d00361eec02f401b876e00bc90c8013001a3b540f580b68007000c00d804703e2003424e848f072e004c006848f005600bc0f583770012009411e884d082d00962b9800d1daa0e740e4801300560f5401781eb06ee00342ef81431246226c2049075026209ea00dc00303e200bc1bb80090b0605242b980e907ae00ac1b0853d0bbe051c2bf40198d5634aa001c003003205240ab8757002d00660f8800d0032006c023848f00260f6490b924107020f6c02e8397005e07ac1bb8009001a39542c4889b114241d43ea9099082e00dc23d80e30799006e1b580ea8033004c0f88009001a1b2c247801a800707c400a80030026006400dc02f06ee0f241ea805d072e0ec42b98026803307c400c8015002e0dac00d827700860bec06a8114803700bc00a801706d649041ce81f1003209dc0f5800903c60e5c02192bd1a9a16942c68d2b05f6222433887d10419006601783770ca2004c1e44003805e005400b80090b4e07c40f5800d0b06114c0a48429076215cc2d280190afe0ed40588003003634ac9238649113609c415982230baa0f74238401b805e0ddc33886791d0614f200cc5730762114c0048583005e07ac1bb8651004e34ac35e853c800715cc1d881490012160c0178015002e07ac1bb80030c9234ac3388679092214f2001c4530162005400b83b5001a07d415980f3081a051c6db88de800300e40008621001a006400183d700560d8487f92cb179a009400d862125961f842f08156804b26943958e508033009401c801903be00fc0008621005e07ac006874b00523f2400f80e9077a02b401d906b045207bc3b5403b80320094017803903be003401f81eb1f92007c074880b002d00a601781eb007200640ef874b004a00a43cd4025807200640ef803f0002188401781eb001a1f8468c92cb0b8a3a747958fc90e2601a402b401980021884017801921ba1f8468c92cb0ff21e6c01d4019807200040178049003e018c398879b002a0f8c00c81770049006601f82db00320eec25c4063805e012400f803f0072000431081eb06ee00340d48dff1f920eec2cf80a705b60f7c9df815c809300340b091fb002d00fe01c80010c4200bc0f587370a2a00fc024835d0e5e474c00b851d23f6007c06e4049807e3b0c000403f8002188428a8737007200bc0f5800d06da0cbc024803f0fc234642e282191d42018c799805782fa10aa024c03900020db419786210a2a1cdc01781eb001a007c79985ed07c605f41ed81211d42002c8e4403f8072000401783770a2210540d4403b8002188401781eb001a171431b85f902cd00e601c80d5007201bc000403980021884006803905ce03ba01cc00306c6000c000802b0c4200bc0f583770012003400991f5003e1e6c065890f1fde19440528d46806f002420b8419027a1372001c00102ee4abc03c4001800600ec3f5803705fe00dc001803b0fd6003401783dd07b241b40008013007e00241b3840f007202048819189027e10fc0ab8139005e0ddc09386ad03163cd201cc037001a000c01d87eb06ce103c395802f20da00040098877007e02048819189087e00e201bc001000600ec3f5802f06ee012401b81a88093004c000403b805e00ec02b80490e6e0042024c057000200ec1da8003005e00340a385e9009202c46b84057807600341ee8367068e103a01dc001007600bc00683bd015a41ac3bf4039801a0c740318584803300bc096879a8003000c83f802f03d60034000803900321d2c03a805701061cdc398878b1f8e3f140a88093072e025402e8705063a063c77e82f909be11a4094846e812b0f5c8378ed48107000c0068075005e07ac00c874b007200047e491990e6a0d841b380dd01b2017409488ad036901d6001907f010600040068075233200bc0f580190e9600e400480950f6a005424a813902d24a7c7a94095805e0ddc1c8804303e101d60178377072200e40f88001000641fc3c58083008700bc0f5800903c602ac1ea4019807207c4000802f03d6) (q (ReplayFast.packedGroup 6 0x3a52016c02d00f100be783845b1e1900b600b800d275e1ad2015c037009d00667e786ad2059001601785c9007e00a40168035001200142ad80350056006400b8031002100ae02e872b0a3600ca002c029005620e401680350012172401f93e1000a114c01890bd04da014201dc0db019d00b601d802d003500ee0208856805b00b403140158e6e00540c58010807303140224033801a219c2dc80ee800700cc00140378e62011a00ec72b004d006e00e84610035007600e844908aa407200ec01d2045007e00f8ff6804b1154230902b09063b3a00fc45b200d007622290388037113c22d901a800b000c01c801d003600dc00f80050265007e013802f0006007c6b8401d803a00dc002401d8006007c01c93a90039008639b8026803b06840c980268037012c29b4019801a008c0994017806a001200ac6b30892006a002c01700a600340048023000a03b4258803b001e005400e81530032021200ec07f00fa20e42e4843123360a1a00cc00f0076003402980090046007406b8be917be2fbc1f98425003211847fc401580ae003c00b80050076003407684b1004a158402980090046009c3b98061003a035c03e870302160d1400a93390fda0324042864b001a023c08b83f317c21104010403b801a0014076801710ce032405e800f00a90016007807d002e00ec430805d00fe00143dd851b0e060054081802703c2180c06b830f251219c404880250ac21dcc0308009003a014c01080fb011e193c1d288eb049a224c3d580b880432f7c5eb8b3115662f84327847e800b003c029803b004e027c3e080890042005c03e88610142474c06b830f251218943388091001a0024011877300c2007403f80430c721a4c1f2806911c6019c002820502b205ec0a081d9248d019e0338be901162ed455e923917dd01a600e800d01ae0c3c00b807d00762184029800900c2008c94480270f8241fc0338bdf20ca2af2033c00d02be031c03386bb08b64092033d02b08aa4122021c0270f821dcc0af80c7060604045ef8bab1772048c559403b81ae0c3c01d401d801a010a00bc053001a0074224844f088a0024011801720450006061800080cb06c40004063a2aa0002030c5e50001017e868800080bb047c000405ba46a000202bc8490001014e8fe800080a3170c000404f900e0002024d1630001011e3fe80008087213c000403fa382000201dc847000100e68c08000806f163c00040358b220002019c575000100be3c9800080571e2400040298f2e0002013c5b7000100962d88000803f15dc000401d800247f4337801d08aa116c00b9038803b0034011901b08c2005c80e401b88aa3fd200cc00101ae003433780231fed005e00085b70f92455406a8252802b066c06b81988027455c000401182960002007d08f0001002633780008007445c000c02f001e000400e83b500060f640158025034e02b490c80130339000e000801d002200242b3800f000605c401781eb03a224140f8939d01510046007801d0002000c0b8802f0022486400a890501b1005600a802f03d6013a008c01d0022003c001802f03d60ddc00b801903e20d549ce801b0756007c491850d020e138a00fc003005e07ac29481070a15006e000823a8033006c00bc01100121674007801d076a0004001802f03d60ddc00682f1092e128c33c83ab0e3a22d444490710f6e1d6c381801703e24d3424c817505aa0d34141832704f203e200bc02f000200740048497002a003c00181eb06aa170424c8107166900560b18002802705b445d4011801e000c0b880090022179c0968015273a025c6bd4011801e0034326800f23f600540018171000201440048169027200bc00685c506da3caa000c00302e200bc004800d0022000400f85c5002600642cf8017002a04e47954019802600643fc80730b99004e007801311de009c00f80ad0066414c000802f002217140f5800d0f36028c7e94019801e004c05680190209005e000800302e2002400b801502d1007e00f835d000200bc00885c50052005a00fc00f002623bc1a48001004e00440018171005e00243cd801500da0d7407e8d7b019a0182009c04700030d9c0068013005e0f741c3906d006e009c00c800f0772000c00092e9006a00cc15988390cce176400f81d103e204140db90d7061215142a180390a321c8c39f4039801a01ac6e7403786ce003401a802720da000c0b88009006e039c431822e806f000c0b88009230e462201ac00f015a0092019c027001e0ee4017800d02e603d414488c8805300540018171005e07ac93e80dc804f00bc013800302e20ddc02d81a8804f4864012c1f10012078c00dc1d10005006610d800e802306bc024800f800605c401783770012003c32485a30806014a007c0030012003c00880af032e07c2008c1250035003e012801b001a003c1ec83dd003600040178377001a17240a98699004a003c1ec801100560354001817100120064013872d01de03b43138089065a00a423081fd0b2e155406884b4805300040178377001a17240a986710036003c01581eb001202642e883970792078c1bd856f00cd009e00d9241001d006600d802b001a044c98980ee802300bc006881d0021003e01785c9001e00040f5837700120034249847d0f360bcc059856f1fde0064830402580360004017800d0d36) (ReplayFast.packedGroup 4 0x350002003400480530045000600280010c3e0052000c00f004e004c008852d0016001400087310e561cdc00b9103000e000c0168058802b009c00980150009005e01380130022002c03c8077010e0462009c005001a005c03c87370439002e0028001001e003422a8463005600e473d84b100a2012402d802700261cdc01d821d0021000e01380170022000c02d80d3005200c2002c001001e0034099801b001611542308ee301be12c4013805f003200140128be8801704cc00b8011003601ac0c58183003e0fd4017400181760034077802b006600dc00080170022003477f818700423ef2000c02b006600dc00e8017002214cc0c180170022002c78886170002016c02481cb10c900de019802b002e00440c1802e806700ac0198037009a3cf42228f4280571154224802b006600dc0268f3a806f005c0bc8010806700f400b88708057118422a8017002200ac0c18f088057005c008818b0055000627c80010e620192015c455002e004401081831e09002e05d802d0066005c008803708aa11842248fa71f46219c015805b0016060c77c400b807a002c0958f9f02fe3c9201bc033002e00447d2845b088a3ebc7d688670056016c01b8efb007a002c0958fa102fe3c9a01bc183002100ce0198fa508ba3a5a019c45508c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30929 : (runProg 6 (evenMask 217) (s30929,get4 s30929 0) p30929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h36 h44 h62 h72 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z7697 u104 104),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4922,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1645,Z5426,Z1645,Z1645⟩,⟨(R u113 Z2555 113),Z6492,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3857,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1155,Z5028,Z1155,Z1155⟩,⟨Z1937,Z5580,Z1937,Z1937⟩,⟨(R u103 Z2816 103),Z6753,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z455,Z4172,Z455,Z455⟩,⟨Z1341,Z5139,Z1341,Z1341⟩,⟨(R u44 Z2197 44),Z5813,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2997 u126 126),Z7233,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z4426,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1486 93),Z5261,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u126 126),(R Z6204 u104 104),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u62 Z3278 62),Z7538,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7740,(R u65 Z28 65)⟩,⟨Z988,(R (R Z4943 u20 20) u84 84),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z6550,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3885,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1192,Z5066,Z1192,Z1192⟩,⟨(R Z1973 u104 104),Z5633,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6828,Z2841,Z2841⟩⟩,⟨⟨Z501,Z4211,Z501,Z501⟩,⟨Z1370,Z5179,Z1370,Z1370⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨Z3044,Z7314,Z3044,Z3044⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4520,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5303,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6354,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3326,(R Z7580 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7782,(R u65 Z65 65)⟩,⟨Z1111,Z4966,Z1111,Z1111⟩,⟨(R Z1815 u100 100),Z5499,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2714 113),Z6600,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4079,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1229,Z5088,Z1229,Z1229⟩,⟨(R u36 Z2042 36),Z5679,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2866,Z6873,Z2866,Z2866⟩⟩,⟨⟨Z536,(R (R Z4266 u20 20) u84 84),Z536,Z536⟩,⟨Z1409,Z5209,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z6046,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7361,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z724,Z4607,Z724,Z724⟩,⟨Z1553,(R (R Z5341 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z6398,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3390,Z7638,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3801,Z7836,(R u1 Z103 1)⟩,⟨Z1136,Z4990,Z1136,Z1136⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5535,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2773,Z6672,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z382 72),Z4130,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1292 93),Z5110,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5737,Z2156,Z2156⟩,⟨Z2893,(R Z7120 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z557,Z4327,Z557,Z557⟩,⟨(R u124 Z1446 124),Z5231,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2329,(R Z6138 u104 104),Z2329,Z2329⟩,⟨(R Z3237 u61 61),(R Z7504 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u16 Z793 16),Z4718,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1591 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6448,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R Z7663 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R Z7707 u104 104),(R u1 Z15 1)⟩,⟨Z936,Z4926,Z936,Z936⟩,⟨Z1654,Z5436,Z1654,Z1654⟩,⟨Z2574,(R Z6504 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z1946,Z5594,Z1946,Z1946⟩,⟨(R u103 Z2821 103),Z6774,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z478,Z4187,Z478,Z478⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨Z2215,Z5846,Z2215,Z2215⟩,⟨(R Z3022 u60 60),Z7251,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4454,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1490 93),Z5267,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6232,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3296 124),(R Z7543 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7747 u104 104),Z35⟩,⟨(R u93 Z1070 93),(R (R Z4948 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z6564,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4054,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1197,Z5072,Z1197,Z1197⟩,⟨(R u103 Z2015 103),Z5639,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2846,Z6838,Z2846,Z2846⟩⟩,⟨⟨Z506,Z4226,Z506,Z506⟩,⟨Z1383,Z5189,Z1383,Z1383⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5994,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u124 Z3082 124),Z7331,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4532,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u44 Z2452 44),Z6366,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3335,Z7592,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7803 u104 104),(R u65 Z69 65)⟩,⟨Z1118,Z4972,Z1118,Z1118⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5512,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2734,(R Z6612 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4094,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u72 Z1241 72),Z5093,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 Z2084 45),Z5697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,Z6882,Z2871,Z2871⟩⟩,⟨⟨Z542,(R (R Z4280 u20 20) u84 84),Z542,Z542⟩,⟨Z1413,Z5215,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6056,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7372 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4656,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3430,Z7642,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z4997,Z1141,Z1141⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨(R Z2782 u126 126),Z6680,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4138,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1307,Z5118,Z1307,Z1307⟩,⟨Z2172,Z5743,Z2172,Z2172⟩,⟨(R u113 Z2933 113),(R Z7146 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4347,Z561,Z561⟩,⟨(R u124 Z1455 124),Z5240,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2334 45),Z6168,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,Z7516,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4906,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),(R Z6461 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,Z7677,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7719,(R u65 Z20 65)⟩,⟨(R Z960 u20 20),Z4932,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1658 u80 80),Z5442,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),Z6530,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1175,Z5050,Z1175,Z1175⟩,⟨Z1950,Z5602,Z1950,Z1950⟩,⟨Z2828,Z6803,Z2828,Z2828⟩⟩,⟨⟨Z489,Z4194,Z489,Z489⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R u124 Z3028 124),(R Z7270 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z594,Z4470,Z594,Z594⟩,⟨(R u93 Z1494 93),Z5281,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6256,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3300,Z7555,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7760,(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z4954,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u100 100),Z5480,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6572 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z289 72),Z4062,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1201,(R (R Z5076 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 Z2022 103),Z5654,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2853,Z6843,Z2853,Z2853⟩⟩,⟨⟨Z510,Z4238,Z510,Z510⟩,⟨Z1396,(R (R Z5197 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u44 Z2255 44),Z6008,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3089 124),Z7341,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4539,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5321 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6380,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3355,(R Z7607 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7809 u104 104),Z88⟩,⟨Z1122,Z4978,Z1122,Z1122⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5517,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u62 Z2749 62),(R Z6626 u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u72 Z334 72),Z4107,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1249 u84 84),Z5098,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2879,Z7008,Z2879,Z2879⟩⟩,⟨⟨Z546,(R (R Z4295 u20 20) u84 84),Z546,Z546⟩,⟨Z1425,Z5221,Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z6072 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7390,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u16 Z778 16),Z4674,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1567 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6420 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7647,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,Z5005,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5566,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z4148,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1316,Z5123,Z1316,Z1316⟩,⟨Z2182,Z5797,Z2182,Z2182⟩,⟨Z2946,(R Z7151 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4367,Z565,Z565⟩,⟨(R u29 Z1470 29),Z5246,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z6186,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z7526,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4910,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1618 16),(R (R Z5403 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2531 49),Z6472,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3527,Z7684,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7731,(R u65 Z24 65)⟩,⟨(R Z983 u84 84),(R (R Z4938 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6538 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3881,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1181,Z5059,Z1181,Z1181⟩,⟨Z1969,Z5619,Z1969,Z1969⟩,⟨(R u103 Z2832 103),Z6813,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z497,Z4202,Z497,Z497⟩,⟨Z1362,Z5173,Z1362,Z1362⟩,⟨(R Z2237 u108 108),Z5958,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3032 124),Z7287,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4498,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5294,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6288,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3310,Z7573,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7770 u104 104),(R u1 Z45 1)⟩,⟨Z1101,Z4960,Z1101,Z1101⟩,⟨(R Z1791 u39 39),Z5493,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),Z6588,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z4071,Z298,Z298⟩,⟨Z1216,(R (R Z5082 u20 20) u84 84),Z1216,Z1216⟩,⟨(R (R u103 Z2027 103) u104 104),Z5659,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2857,Z6855,Z2857,Z2857⟩⟩,⟨⟨Z519,(R (R Z4254 u20 20) u84 84),Z519,Z519⟩,⟨Z1403,(R (R Z5203 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6020,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7349,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4595,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6388,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3376,Z7626,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R Z7816 u104 104),(R u1 Z99 1)⟩,⟨Z1132,Z4984,Z1132,Z1132⟩,⟨(R u36 Z1831 36),Z5527,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2763,Z6658,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z342 103),Z4123,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1267 29),Z5104,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z5724,Z2136,Z2136⟩,⟨(R Z2889 u104 104),Z7089,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z551,Z4314,Z551,Z551⟩,⟨Z1440,Z5226,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3216,Z7495,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z784 16),Z4691,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1581 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z141,Z141⟩,⟨Z1149,Z5011,Z1149,Z1149⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨Z2796,Z6730,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5131,Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z5803,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2976 124),Z7217,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4394,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1477 29),Z5253,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z6194,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u62 Z3268 62),Z7534,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z908,Z4916,Z908,Z908⟩,⟨(R u16 Z1626 16),(R (R Z5414 u20 20) u84 84),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,Z7691,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7702,(R u1 Z5 1)⟩,⟨(R Z932 u84 84),Z4923,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1647,Z5427,Z1647,Z1647⟩,⟨(R u113 Z2556 113),Z6494,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1158,Z5037,Z1158,Z1158⟩,⟨Z1940,Z5583,Z1940,Z1940⟩,⟨Z2817,Z6763,Z2817,Z2817⟩⟩,⟨⟨Z459,Z4174,Z459,Z459⟩,⟨Z1344,Z5141,Z1344,Z1344⟩,⟨(R u44 Z2198 44),Z5839,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2999,Z7237,Z2999,Z2999⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4427,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1487 93),Z5262,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3279 62),(R Z7540 u104 104),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7742 u104 104),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4945 u20 20) u84 84),Z1042,Z1042⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨(R Z1974 u104 104),Z5634,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,(R Z6831 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z502,Z4212,Z502,Z502⟩,⟨Z1375,Z5182,Z1375,Z1375⟩,⟨(R u44 Z2243 44),Z5988,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3051,Z7320,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4527,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5306,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6356,Z2435,Z2435⟩,⟨Z3328,Z7588,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7789,(R u65 Z66 65)⟩,⟨Z1114,Z4967,Z1114,Z1114⟩,⟨(R u36 Z1819 36),Z5502,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2719 113),(R Z6606 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4080,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u72 Z1230 72),Z5089,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2044,Z5688,Z2044,Z2044⟩,⟨Z2867,Z6876,Z2867,Z2867⟩⟩,⟨⟨Z537,(R (R Z4270 u20 20) u84 84),Z537,Z537⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7362 u104 104),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4619,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1554 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),Z6400,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3420,Z7639,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,Z7845,(R u1 Z104 1)⟩,⟨Z1137,Z4991,Z1137,Z1137⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5536,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2776,Z6673,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z385 72),Z4131,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1293 93),Z5111,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z5738,Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z7131,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,Z4334,Z558,Z558⟩,⟨(R u124 Z1449 124),Z5234,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2331 45),(R Z6140 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,Z7506,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z796 16),Z4719,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1592 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6452,Z2522,Z2522⟩,⟨Z3496,(R Z7666 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R Z7708 u104 104),(R u1 Z16 1)⟩,⟨(R Z957 u20 20),Z4928,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1655 u80 80),Z5437,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z6512,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1169,Z5043,Z1169,Z1169⟩,⟨Z1947,Z5597,Z1947,Z1947⟩,⟨Z2822,Z6778,Z2822,Z2822⟩⟩,⟨⟨Z483,(R (R Z4190 u20 20) u84 84),Z483,Z483⟩,⟨Z1354,Z5147,Z1354,Z1354⟩,⟨Z2229,Z5849,Z2229,Z2229⟩,⟨(R Z3023 u60 60),Z7256,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4455,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1491 93),Z5278,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6240,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3297 124),(R Z7544 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7754,(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R Z4951 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z6565,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4055,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1198,(R (R Z5073 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u103 Z2016 103),Z5643,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2847,Z6839,Z2847,Z2847⟩⟩,⟨⟨Z507,Z4227,Z507,Z507⟩,⟨Z1386,(R (R Z5193 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u44 Z2249 44),Z5996,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3083 124),Z7332,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4534,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5316 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6368,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3337,Z7596,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7804 u104 104),(R u65 Z70 65)⟩,⟨Z1119,Z4973,Z1119,Z1119⟩,⟨(R u36 Z1824 36),Z5514,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2737,(R Z6616 u104 104),Z2737,Z2737⟩⟩,⟨⟨(R u72 Z331 72),Z4095,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1242,Z5095,Z1242,Z1242⟩,⟨(R u109 Z2110 109),Z5698,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2873,(R Z6951 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z543,(R (R Z4286 u20 20) u84 84),Z543,Z543⟩,⟨Z1414,Z5216,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3169 62),(R Z7374 u104 104),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z773 u80 80),Z4658,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7643,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z4998,Z1142,Z1142⟩,⟨(R u45 Z1879 45),Z5553,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2784 u126 126),Z6682,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4142,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1309,Z5120,Z1309,Z1309⟩,⟨Z2179,Z5746,Z2179,Z2179⟩,⟨(R u113 Z2934 113),(R Z7148 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4354,Z562,Z562⟩,⟨(R u124 Z1458 124),Z5241,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6172,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3259,Z7522,Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4907,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,(R (R Z5397 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R Z6462 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3503,Z7678,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,Z7724,(R u65 Z21 65)⟩,⟨Z962,Z4933,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z6532,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z257,Z3878,Z257,Z257⟩,⟨Z1178,Z5053,Z1178,Z1178⟩,⟨Z1957,Z5603,Z1957,Z1957⟩,⟨(R u103 Z2829 103),Z6805,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z491,Z4195,Z491,Z491⟩,⟨Z1358,Z5161,Z1358,Z1358⟩,⟨Z2234,Z5865,Z2234,Z2234⟩,⟨(R u124 Z3029 124),(R Z7271 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z599,Z4471,Z599,Z599⟩,⟨(R u93 Z1495 93),Z5284,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6260,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3307 124),Z7560,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z7761,(R u1 Z41 1)⟩,⟨Z1091,Z4955,Z1091,Z1091⟩,⟨(R Z1762 u100 100),Z5488,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 Z2659 124),Z6578,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z290,Z4063,Z290,Z290⟩,⟨Z1203,(R (R Z5077 u20 20) u84 84),Z1203,Z1203⟩,⟨(R (R u103 Z2024 103) u104 104),Z5656,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2854,Z6847,Z2854,Z2854⟩⟩,⟨⟨Z511,Z4239,Z511,Z511⟩,⟨Z1400,(R (R Z5199 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6010,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u124 Z3091 124),Z7342,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z696,Z4550,Z696,Z696⟩,⟨(R u93 Z1527 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6382,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3357,(R Z7608 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7810 u104 104),(R u1 Z89 1)⟩,⟨Z1124,Z4979,Z1124,Z1124⟩,⟨(R u36 Z1828 36),Z5520,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2750,(R Z6628 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4118,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1254,Z5101,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2881,(R Z7015 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z547,(R (R Z4298 u20 20) u84 84),Z547,Z547⟩,⟨(R (R Z1437 u20 20) u60 60),Z5222,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7391,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u16 Z780 16),Z4676,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1568 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z7651,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5006,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5567,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2789,Z6705,Z2789,Z2789⟩⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,⟨Z1321,Z5126,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z5798,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2965 62),Z7164,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z568,Z4370,Z568,Z568⟩,⟨(R u29 Z1471 29),Z5249,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6188,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3264,Z7530,Z3264,Z3264⟩⟩,⟨⟨Z883,Z4912,Z883,Z883⟩,⟨(R u16 Z1623 16),(R (R Z5404 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2532 49),Z6473,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,Z7687,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7733 u104 104),(R u65 Z25 65)⟩,⟨(R Z984 u84 84),(R (R Z4939 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5453,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6540 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3882,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1183,Z5060,Z1183,Z1183⟩,⟨Z1970,Z5620,Z1970,Z1970⟩,⟨(R u103 Z2833 103),Z6817,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z498,Z4203,Z498,Z498⟩,⟨Z1364,Z5174,Z1364,Z1364⟩,⟨(R Z2238 u108 108),Z5976,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3033 124),Z7291,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4510,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5297,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6292,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3314 u126 126),Z7576,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z7771 u104 104),(R u65 Z62 65)⟩,⟨Z1102,Z4961,Z1102,Z1102⟩,⟨(R u103 Z1808 103),Z5494,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2705 u61 61),Z6592,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z300,Z4074,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5083 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5662,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2859,(R Z6857 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z522,(R (R Z4256 u20 20) u84 84),Z522,Z522⟩,⟨Z1406,(R (R Z5204 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z6024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3100 124),Z7353,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4599,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6392,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7634,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,Z7833,(R u1 Z100 1)⟩,⟨Z1133,Z4985,Z1133,Z1133⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5528,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2764,Z6660,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z344 103),Z4124,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1281 93),Z5106,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2150 44),Z5732,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2890 u104 104),(R Z7099 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z554,Z4318,Z554,Z554⟩,⟨Z1442,Z5228,Z1442,Z1442⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3233 u61 61),Z7500,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u16 Z787 16),Z4694,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1582 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7659,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3852,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1151,Z5022,Z1151,Z1151⟩,⟨Z1931,Z5573,Z1931,Z1931⟩,⟨(R Z2810 u39 39),Z6738,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5132,Z1329,Z1329⟩,⟨Z2187,Z5806,Z2187,Z2187⟩,⟨(R u124 Z2986 124),(R Z7219 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z573,Z4402,Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),Z5254,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2360 109),Z6198,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3272,Z7535,Z3272,Z3272⟩⟩,⟨⟨Z926,Z4917,Z926,Z926⟩,⟨Z1628,Z5419,Z1628,Z1628⟩,⟨(R u113 Z2552 113),Z6485,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3545,Z7692,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7704,(R u1 Z8 1)⟩,⟨(R Z933 u84 84),Z4924,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1650,Z5430,Z1650,Z1650⟩,⟨(R u113 Z2557 113),Z6496,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,Z5038,Z1160,Z1160⟩,⟨Z1943,Z5592,Z1943,Z1943⟩,⟨Z2818,Z6767,Z2818,Z2818⟩⟩,⟨⟨Z471,Z4175,Z471,Z471⟩,⟨Z1347,Z5142,Z1347,Z1347⟩,⟨(R u44 Z2199 44),Z5842,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3018,Z7238,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z580 44),Z4434,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1488 93),Z5263,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6214,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 Z3280 62),(R Z7541 u104 104),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7743 u104 104),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R (R Z4946 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1723 36),Z5460,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z4050,Z282,Z282⟩,⟨Z1195,Z5068,Z1195,Z1195⟩,⟨Z1975,Z5637,Z1975,Z1975⟩,⟨Z2844,Z6834,Z2844,Z2844⟩⟩,⟨⟨Z503,Z4219,Z503,Z503⟩,⟨Z1380,Z5183,Z1380,Z1380⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5990,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u124 Z3079 124),Z7322,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4528,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5309,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6360,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3331,(R Z7589 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,Z7790,(R u65 Z67 65)⟩,⟨Z1116,Z4968,Z1116,Z1116⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5505,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2720 113),(R Z6608 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4087,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u72 Z1235 72),Z5090,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u36 Z2047 36),Z5693,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2868,Z6877,Z2868,Z2868⟩⟩,⟨⟨Z539,(R (R Z4272 u20 20) u84 84),Z539,Z539⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7364,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z750,Z4651,Z750,Z750⟩,⟨(R u29 Z1555 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6404,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,Z7640,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3822,Z7847,(R u65 Z115 65)⟩,⟨Z1139,Z4993,Z1139,Z1139⟩,⟨(R u36 Z1837 36),Z5537,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z391 72),Z4134,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1299 93),Z5114,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z5739,Z2170,Z2170⟩,⟨(R u49 Z2902 49),(R Z7137 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,Z4336,Z559,Z559⟩,⟨Z1451,Z5236,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6148,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3246,Z7513,Z3246,Z3246⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4904,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6454,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7709 u104 104),(R u1 Z18 1)⟩,⟨(R Z958 u20 20),Z4930,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1656 u80 80),Z5438,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2576 49),Z6524,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,Z5046,Z1170,Z1170⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨(R u103 Z2823 103),Z6794,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z486,(R (R Z4191 u20 20) u84 84),Z486,Z486⟩,⟨Z1355,Z5158,Z1355,Z1355⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨(R Z3024 u60 60),(R Z7266 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4466,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1492 93),Z5279,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6244,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3298,(R Z7545 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7755,(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z4952,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u100 100),Z5476,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2617 113),Z6568,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4058 u20 20) u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1199,(R (R Z5074 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u103 Z2020 103),Z5646,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2850,(R Z6840 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z508,Z4231,Z508,Z508⟩,⟨Z1394,(R (R Z5194 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5998 u104 104),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u124 Z3085 124),Z7334,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6370 u104 104),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3339,(R Z7597 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R Z7807 u104 104),(R u65 Z71 65)⟩,⟨Z1120,Z4974,Z1120,Z1120⟩,⟨(R u36 Z1825 36),Z5515,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u62 Z2742 62),(R Z6620 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z332 72),Z4099,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u72 Z1243 72),Z5096,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2115 109),Z5701,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2875,Z6953,Z2875,Z2875⟩⟩,⟨⟨Z544,(R (R Z4290 u20 20) u84 84),Z544,Z544⟩,⟨Z1416,Z5217,Z1416,Z1416⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z7376 u104 104),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4659,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,(R Z7644 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z5001,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5554,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),Z6684,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4146,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1311,Z5121,Z1311,Z1311⟩,⟨Z2180,Z5749,Z2180,Z2180⟩,⟨(R u113 Z2939 113),(R Z7149 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,Z4355,Z563,Z563⟩,⟨(R Z1460 u84 84),Z5242,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2336 45),Z6180,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,(R Z7523 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4908,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z5398 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6464 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7726,(R u65 Z22 65)⟩,⟨Z979,Z4936,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5448,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6534,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z266,Z3879,Z266,Z266⟩,⟨Z1179,(R (R Z5057 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1967,Z5604,Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z6808,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z492,Z4198,Z492,Z492⟩,⟨Z1359,Z5164,Z1359,Z1359⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R u124 Z3030 124),Z7283,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z605,Z4478,Z605,Z605⟩,⟨(R u93 Z1496 93),Z5292,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R Z6264 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3308 124),Z7567,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z7762,(R u1 Z43 1)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨(R u124 Z2665 124),Z6580,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z291,Z4066,Z291,Z291⟩,⟨Z1205,(R (R Z5079 u20 20) u84 84),Z1205,Z1205⟩,⟨(R (R u103 Z2025 103) u104 104),Z5657,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2855,(R Z6848 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1401,(R (R Z5201 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6012,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u124 Z3093 124),(R Z7345 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z714,Z4551,Z714,Z714⟩,⟨(R u93 Z1528 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6384,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3359,(R Z7609 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R Z7811 u104 104),(R u1 Z90 1)⟩,⟨Z1125,Z4980,Z1125,Z1125⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5521,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u62 Z2754 62),Z6654,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4119,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1255 29),Z5102,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z5720,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2884,Z7086,Z2884,Z2884⟩⟩,⟨⟨Z548,(R (R Z4310 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1438 u20 20) u60 60),Z5223,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7492,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u16 Z781 16),Z4678,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1569 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R Z7652 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,Z5007,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5568,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2791,Z6708,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5127,Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z5801,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2970 u60 60),Z7166,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u44 Z569 44),Z4374,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1473 29),Z5251,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6192,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 Z3266 62),(R Z7531 u104 104),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R Z906 u20 20),Z4914,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1624,(R (R Z5408 u20 20) u84 84),Z1624,Z1624⟩,⟨(R u113 Z2549 113),Z6474,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,Z7688,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7735,(R u65 Z26 65)⟩,⟨(R Z985 u84 84),(R (R Z4940 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3883,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1187,Z5062,Z1187,Z1187⟩,⟨(R Z1971 u104 104),Z5621,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2835,Z6818,Z2835,Z2835⟩⟩,⟨⟨Z499,Z4206,Z499,Z499⟩,⟨Z1368,Z5177,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z5980,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3034 124),Z7311,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4518,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1500,Z5298,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7773 u104 104),(R u65 Z63 65)⟩,⟨Z1107,Z4962,Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z5495,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),Z6596,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z317,Z4075,Z317,Z317⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5084 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2029 103),Z5674,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2862,(R Z6862 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z531,(R (R Z4258 u20 20) u84 84),Z531,Z531⟩,⟨Z1407,(R (R Z5207 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6028,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7354 u104 104),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4604,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z6396,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R Z7635 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,Z7834,(R u1 Z101 1)⟩,⟨Z1134,Z4986,Z1134,Z1134⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5531,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4126 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5108,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),Z5733,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2891 u104 104),(R Z7110 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z555,Z4319,Z555,Z555⟩,⟨(R u124 Z1443 124),Z5229,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2326 109),Z6116,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u61 61),Z7502,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u16 Z789 16),Z4696,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1583 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7661 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3854,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1152,Z5023,Z1152,Z1152⟩,⟨Z1934,Z5576,Z1934,Z1934⟩,⟨(R Z2812 u39 39),Z6747,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5133,Z1330,Z1330⟩,⟨(R Z2188 u108 108),Z5807,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2987 124),Z7227,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4406,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1484 93),Z5257,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6200,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3273,Z7536,Z3273,Z3273⟩⟩,⟨⟨Z927,Z4920,Z927,Z927⟩,⟨Z1639,Z5424,Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z6489,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3546,Z7694,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7706 u104 104),(R u1 Z12 1)⟩,⟨Z934,Z4925,Z934,Z934⟩,⟨(R Z1653 u80 80),Z5434,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),Z6500,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z5041,Z1164,Z1164⟩,⟨Z1945,Z5593,Z1945,Z1945⟩,⟨(R u103 Z2819 103),(R Z6771 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z475,Z4186,Z475,Z475⟩,⟨Z1348,Z5143,Z1348,Z1348⟩,⟨Z2209,Z5843,Z2209,Z2209⟩,⟨(R Z3020 u60 60),(R Z7249 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4447,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1489 93),Z5264,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6224,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3295 124),(R Z7542 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7745 u104 104),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),(R (R Z4947 u20 20) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1737,Z5463,Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4051,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1196,Z5069,Z1196,Z1196⟩,⟨(R Z1976 u104 104),Z5638,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2845,Z6836,Z2845,Z2845⟩⟩,⟨⟨Z504,Z4220,Z504,Z504⟩,⟨Z1381,Z5186,Z1381,Z1381⟩,⟨(R u44 Z2246 44),Z5992,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3080 124),(R Z7324 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4531,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2445 16),Z6364,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3333,Z7591,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7795,(R u65 Z68 65)⟩,⟨Z1117,Z4970,Z1117,Z1117⟩,⟨(R u36 Z1822 36),Z5510,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2731,(R Z6610 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z329 72),Z4088,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u72 Z1237 72),Z5091,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5694,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2870,Z6880,Z2870,Z2870⟩⟩,⟨⟨Z541,(R (R Z4278 u20 20) u84 84),Z541,Z541⟩,⟨Z1412,Z5213,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6054,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7371 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),Z4652,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6408,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5541,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2781 u126 126),Z6678,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4135,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1304,Z5116,Z1304,Z1304⟩,⟨Z2171,Z5742,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z7139,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4343,Z560,Z560⟩,⟨(R u124 Z1452 124),Z5238,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2333 45),Z6150,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3256,(R Z7514 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4905 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6456,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R Z7711 u104 104),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),Z4931,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1657 u80 80),Z5439,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2577 49),Z6528,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1172,Z5047,Z1172,Z1172⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨(R u103 Z2827 103),(R Z6798 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z488,(R (R Z4192 u20 20) u84 84),Z488,Z488⟩,⟨Z1356,Z5159,Z1356,Z1356⟩,⟨Z2232,Z5856,Z2232,Z2232⟩,⟨(R u124 Z3026 124),(R Z7267 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z593,Z4467,Z593,Z593⟩,⟨(R u93 Z1493 93),Z5280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6252,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3299,Z7553,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7758,(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z4953,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u100 100),Z5477,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2628,(R Z6570 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4060 u20 20) u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1200,(R (R Z5075 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u103 Z2021 103),Z5649,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2852,Z6842,Z2852,Z2852⟩⟩,⟨⟨Z509,Z4234,Z509,Z509⟩,⟨Z1395,(R (R Z5196 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6000 u104 104),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u124 Z3087 124),Z7338,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z671,Z4538,Z671,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5320 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6372 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3351,(R Z7606 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3739,(R Z7808 u104 104),Z87⟩,⟨Z1121,Z4975,Z1121,Z1121⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5516,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u62 Z2748 62),(R Z6624 u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4106,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u72 Z1247 72),Z5097,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2116 109),Z5704,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,Z6995,Z2877,Z2877⟩⟩,⟨⟨Z545,(R (R Z4294 u20 20) u84 84),Z545,Z545⟩,⟨Z1419,Z5218,Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6070 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7383,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z776,Z4671,Z776,Z776⟩,⟨(R u29 Z1566 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z6418 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z7646,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,Z5003,Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z5555,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),Z6700,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z4147,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1315,Z5122,Z1315,Z1315⟩,⟨Z2181,Z5796,Z2181,Z2181⟩,⟨Z2942,(R Z7150 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z564,Z4366,Z564,Z564⟩,⟨(R u29 Z1469 29),Z5243,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6184,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3261,Z7525,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4909,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1612 16),(R (R Z5399 u20 20) u84 84),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2530 49),Z6470,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z7681,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7729,(R u65 Z23 65)⟩,⟨Z980,(R (R Z4937 u20 20) u84 84),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5449,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1180,Z5058,Z1180,Z1180⟩,⟨Z1968,Z5618,Z1968,Z1968⟩,⟨Z2831,(R Z6810 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z496,Z4199,Z496,Z496⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨(R Z2236 u108 108),Z5956,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3031 124),Z7286,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4486,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5293,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6272,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3309 124),(R Z7570 u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7767,(R u1 Z44 1)⟩,⟨Z1099,Z4959,Z1099,Z1099⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨(R (R Z2677 u84 84) u100 100),Z6582,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z293,Z4070,Z293,Z293⟩,⟨Z1210,(R (R Z5081 u20 20) u84 84),Z1210,Z1210⟩,⟨(R (R u103 Z2026 103) u104 104),Z5658,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2856,Z6851,Z2856,Z2856⟩⟩,⟨⟨Z518,Z4251,Z518,Z518⟩,⟨Z1402,(R (R Z5202 u20 20) u84 84),Z1402,Z1402⟩,⟨(R (R u44 Z2265 44) u60 60),Z6016,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3096 124),Z7348,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4594,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6386,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3373,(R Z7611 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7814 u104 104),(R u1 Z91 1)⟩,⟨Z1128,Z4982,Z1128,Z1128⟩,⟨(R u36 Z1830 36),Z5523,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2757,Z6656,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z341 103),Z4122,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1266 29),Z5103,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,Z5721,Z2133,Z2133⟩,⟨(R Z2887 u104 104),(R Z7087 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z550,(R (R Z4311 u20 20) u84 84),Z550,Z550⟩,⟨(R (R Z1439 u20 20) u60 60),Z5224,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7493 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),Z4679,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1580 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3470,Z7655,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5008,Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5571,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2794,Z6712,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z5802,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2975 124),(R Z7207 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4378,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),Z5252,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6193,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 Z3267 62),Z7533,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z907 u20 20),Z4915,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1625 16),(R (R Z5411 u20 20) u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2550 113),Z6476,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,(R Z7689 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7736,(R u65 Z27 65)⟩,⟨(R Z986 u84 84),(R (R Z4941 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3884,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1190,Z5064,Z1190,Z1190⟩,⟨(R Z1972 u104 104),Z5624,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6824,Z2840,Z2840⟩⟩,⟨⟨Z500,Z4210,Z500,Z500⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z5982,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7312 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4519,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5299,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,Z7578,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R Z7775 u104 104),(R u65 Z64 65)⟩,⟨Z1108,Z4965,Z1108,Z1108⟩,⟨Z1811,Z5498,Z1811,Z1811⟩,⟨(R u113 Z2713 113),Z6598,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4078,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5087 u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u36 Z2041 36),Z5675,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2864,Z6869,Z2864,Z2864⟩⟩,⟨⟨Z534,(R (R Z4262 u20 20) u84 84),Z534,Z534⟩,⟨Z1408,Z5208,Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z6034,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7357,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z722,Z4606,Z722,Z722⟩,⟨(R Z1552 u126 126),(R (R Z5340 u20 20) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2494 49),Z6397,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,Z7835,(R u1 Z102 1)⟩,⟨Z1135,Z4987,Z1135,Z1135⟩,⟨(R u36 Z1834 36),Z5533,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2772,Z6668,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4128 u20 20) u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1287 93),Z5109,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),Z5734,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2892 u104 104),Z7116,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z556,Z4322,Z556,Z556⟩,⟨Z1445,Z5230,Z1445,Z1445⟩,⟨(R u109 Z2328 109),Z6130,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u61 61),Z7503,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u16 Z790 16),Z4706,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1590 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6445,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7662 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3855,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1154,Z5025,Z1154,Z1154⟩,⟨Z1936,Z5577,Z1936,Z1936⟩,⟨Z2815,Z6748,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),Z4171,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5137,Z1335,Z1335⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u124 Z2988 124),(R Z7230 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4418,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1485 93),Z5259,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),(R Z6202 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3274,Z7537,Z3274,Z3274⟩⟩,⟨⟨Z929,(R (R Z4921 u20 20) u84 84),Z929,Z929⟩,⟨Z1641,Z5425,Z1641,Z1641⟩,⟨(R u113 Z2554 113),Z6490,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3547,Z7696,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30929 ok30929)
