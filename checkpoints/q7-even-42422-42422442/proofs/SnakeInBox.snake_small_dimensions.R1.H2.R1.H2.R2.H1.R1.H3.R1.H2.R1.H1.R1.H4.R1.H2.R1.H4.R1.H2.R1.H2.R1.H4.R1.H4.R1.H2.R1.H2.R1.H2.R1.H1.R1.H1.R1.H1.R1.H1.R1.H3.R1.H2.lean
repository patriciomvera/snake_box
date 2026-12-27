import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 10478164998020038606860) (lf 9371729701549977747484) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 1044909887320424456) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 117658348077086) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404100) (lf 16845488142) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282128667113555558440) (lf 140747421515796) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911367) (lf 6641602564839673528336) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 9371756731943835041836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 15973179502) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186217) (lf 17180917808) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 30238650343447) (lf 6641602569237720039448) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509769) (lf 972885282054144068) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105473) (lf 1062977062656868400) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 105563585773596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 9003074032256896827400) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728186064937) (lf 7084333443002902364200) (lf 57728186064937) (lf 57728186064937)) (node (lf 7047159881) (lf 1130538755930636302) (lf 7047159881) (lf 7047159881)) (node (lf 7449960523) (lf 135249997512726) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035244958226898321416) (lf 9371729694952907980816) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015105872015) (lf 7896161321232462676012) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 1130511269615927332) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663525096) (lf 129756868477016) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633258007) (lf 7896071254737473241142) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 1130537661385048152) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 8781713156148537688168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 6346436652957855711262) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 1130531058946473992) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 972854491231944716) (lf 15638241477) (lf 15638241477))) (node (node (lf 1946263557) (lf 83572547584016) (lf 1946263557) (lf 1946263557)) (node (lf 3020251147) (lf 7379562412976084877352) (lf 3020251147) (lf 3020251147)) (node (lf 1925323) (lf 1130534358286712852) (lf 1925323) (lf 1925323)) (node (lf 131957302001836) (lf 9445705825730765193238) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 7748434236364146507923) (lf 7896071233846752313360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 7379517380278345973806) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 972868789379727398) (lf 1761367) (lf 1761367)) (node (lf 134705476960436) (lf 747687701318516772) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 48929945346057) (lf 6198817663272125448220) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 7822320312737077985344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 639585917635510280) (lf 6510321749) (lf 6510321749)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109426215) (lf 95668115193886) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 11806492703664705568816) (lf 137998104985612) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 7822131135164449013776) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416781) (lf 1376296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958031) (lf 11007123492) (lf 1958031) (lf 1958031)) (node (lf 17114718443) (lf 11140464678) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339658901) (lf 131951059927056) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 8855392014166615818286) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 127553751547952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 1107976775717486630) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 972861642219094152) (lf 92369446043676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 131954281152576) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 118756383326216) (lf 8523603999) (lf 8523603999)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 8855247889082935050268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 1753174) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 7969876220142187741192) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110510650499205) (lf 3342703) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 9372026940224896368670) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646727) (lf 137998239137806) (lf 1646727) (lf 1646727)) (node (lf 132506789404841) (lf 9445705824631253565460) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6420178585566483398790) (lf 7822194185559232315408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060971) (lf 100067101294636) (lf 61026184060971) (lf 61026184060971)) (node (lf 1089988771796639890) (lf 16510050422) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084186161) (lf 15838576696) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 47832447049751) (lf 8855211858086892765208) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460757) (lf 109963242962996) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307448473) (lf 1130533261996294212) (lf 119311307448473) (lf 119311307448473)) (node (lf 70926084087873) (lf 1099008059235991600) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 116558702215196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 738675560167014408) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 9395634188) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 89464347826477860678582308) (lf 95668786282536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14564270277) (lf 1130493676355878932) (lf 14564270277) (lf 14564270277)) (node (lf 16040943787) (lf 8560027923010472411158) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 98965710602256) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071952929991475342) (lf 8855401020266358947884) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 1130531060825522212) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 140751984918616) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 7822284261949826400280) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8855337975369133785142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1130534363923857512) (lf 1810587) (lf 1810587)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 125905424130181) (lf 92369580261406) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292319) (lf 1130537656016338952) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 8707836057283482812428) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 6715317483540607893520) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 105564391079976) (lf 11611234443) (lf 11611234443)) (node (lf 614413) (lf 16845553686) (lf 614413) (lf 614413)) (node (lf 69826438291503) (lf 8781713111068560949270) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 9371810759746200797200) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 100067235512366) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 1130533259983028262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 90163711967268) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846101) (lf 86871887822876) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 7896161332227578953792) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 666607514862911496) (lf 6241820701) (lf 6241820701)) (lf 3457297))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218610196615) (lf 7084369466302363254814) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 1044920335097200652) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577847527) (lf 8707908115977032499214) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 6346436645261274316816) (lf 87420906365067) (lf 87420906365067)) (node (lf 90673421184014633310388236) (lf 7084333445201925619756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 598033) (lf 1269808) (lf 598033) (lf 598033)) (node (lf 16040911023) (lf 127554489745446) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 139647641436176) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 138004682096688) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 8781623047872106397734) (lf 2056427) (lf 2056427))) (node (node (lf 118757524668552) (lf 6715389547731715719196) (lf 118757524668552) (lf 118757524668552)) (node (lf 417835) (lf 116561655005256) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 135249057988616) (lf 15101321375) (lf 15101321375)) (lf 3473695)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 8117414155484147122316) (lf 7084369465202851627036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 139653010145376) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 9445615746041636225032) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3162487) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 6420241649148895789096) (lf 57727112241161) (lf 57727112241161)) (node (lf 126458200129670) (lf 972862741193359374) (lf 126458200129670) (lf 126458200129670)) (node (lf 128108474212521) (lf 91269531746326) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140973581) (lf 9371720687753653223440) (lf 1140973581) (lf 1140973581)) (node (lf 25841409253391) (lf 7896071249239915102252) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 17181925504) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969201) (lf 118760409858116) (lf 8657969201) (lf 8657969201))) (node (node (lf 118207768879251) (lf 6715398552731947221016) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098981675319574676) (lf 9371909858729212428340) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 977398781112287384) (lf 1130537660042870852) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141303419248833) (lf 1062977062656868408) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 117658213859356) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 85221278351368) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 127552744914956) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 6346364587667236257808) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 7379508369780556333096) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270217) (lf 85222083723284) (lf 14564270217) (lf 14564270217)) (node (lf 7584194605) (lf 82467130572822) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 7379517363785671557136) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 1409068) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 1098968479434702884) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 140753058660456) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 9371900852629469298742) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 1130537662727225452) (lf 1826971) (lf 1826971)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 810742502202318980) (lf 8855211861385427648542) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325151) (lf 698140415009931276) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 91268994875406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (node (lf 15771984011) (lf 116559507521576) (lf 15771984011) (lf 15771984011)) (node (lf 565261) (lf 137998776074262) (lf 565261) (lf 565261)) (node (lf 13503584177088541540398) (lf 107763145932836) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 83418980840614172431630340) (lf 109960827043856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416572945) (lf 7896071250339426730030) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967054551) (lf 1130537658029604902) (lf 14967054551) (lf 14967054551)) (node (lf 140204310323415) (lf 1071946878650023972) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252196339615170568) (lf 6420223628153316507676) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 675614714117668872) (lf 14832803997) (lf 14832803997)) (lf 3326231))) (node (node (node (lf 79791760533807327459983364) (lf 3539297) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 9371765731446508404766) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9932570644) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 7084306408210998558736) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510157841) (lf 2056248) (lf 6510157841) (lf 6510157841)) (node (lf 62129856946281) (lf 458800) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 85772107743256) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308953267) (lf 1425454) (lf 16308953267) (lf 16308953267)) (node (lf 48933972287513) (lf 138001863180344) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457138711704186097745982) (lf 118753161838640) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286299) (lf 94568469331996) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 1638472) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 8707610875103090622472) (lf 2089183) (lf 2089183)) (lf 3227941)))) (node (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 9371765730346996776988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 2080894) (lf 4094009373) (lf 4094009373)) (node (lf 1594336947366314084) (lf 8707908112678497615880) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 8264916056523206393896) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899512329) (lf 1130533258372415502) (lf 4899512329) (lf 4899512329)) (node (lf 8855486620552901755048) (lf 118757322850326) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175837705) (lf 7822203192758487072784) (lf 26939175837705) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 8855337969871575646252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632852) (lf 137999715532836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 134153572876356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615582834823) (lf 95667712540696) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 1474612) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 1130531064315183192) (lf 1007711) (lf 1007711)) (node (lf 1157564758318907584) (lf 9076843027138708570180) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927599370633253) (lf 9372026939125384740892) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4228243487) (lf 882790748243132424) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 140746884644876) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946263563) (lf 7084234350616960499728) (lf 1946263563) (lf 1946263563)) (node (lf 1044928033423917192) (lf 7084369471799921393704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 972862741596012564) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 1071939182068629526) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 100065222246416) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 98967723868206) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 91269867372582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 135255903092846) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13745439023113) (lf 131951596797976) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161190) (lf 131953610063926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 76974940848136) (lf 2056395) (lf 2056395)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3211609) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049348) (lf 7084333437505344225310) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806208975238779568176) (lf 1130493675819008012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 130851414065166) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907479523466) (lf 6420178585559972954128) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131661) (lf 9371909852132142661672) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958091) (lf 1130533258909286422) (lf 1958091) (lf 1958091)) (node (lf 132507192058031) (lf 130852890460196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 9371900831738748370960) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 7822320302841473335342) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 16844783664) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280365750) (lf 8707908128071660404772) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119307280507029) (lf 7379454319987958022172) (lf 119307280507029) (lf 119307280507029)) (node (lf 11511056563710617518104) (lf 117660629778496) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8523620447) (lf 91268592222216) (lf 8523620447) (lf 8523620447)) (lf 3375389))) (node (node (node (lf 79791760605869320014209028) (lf 3228009) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981128999046) (lf 105563719991326) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111478853765) (lf 1153006726154289164) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 129752305074196) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745239183) (lf 92368640737296) (lf 11745239183) (lf 11745239183)) (node (lf 130304812884109) (lf 7379508371979579588652) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 15570526312) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 15838576688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 6715371531134182948888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 9371765743541136310324) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691792317210438467608) (lf 138004547862584) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445881521099734106334) (lf 135247849521200) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 7084333436405832597532) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 131955623329876) (lf 1564843) (lf 1564843)) (node (lf 6510338137) (lf 972852292208689160) (lf 6510338137) (lf 6510338137)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3457321) (lf 90117) (lf 90117)) (node (lf 85837127663780156267462668) (lf 6715425576528734748700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 131955757547606) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 1062924286098341896) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370119) (lf 3244399) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 9371909846634584522782) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554259588) (lf 738675560569667598) (lf 125358554259588) (lf 125358554259588)) (node (lf 13282160193960348811304) (lf 81367618945044) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671480967) (lf 6715389541134645952528) (lf 10671480967) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 7084369473998944649260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 16846274670) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 13153894456) (lf 7584194665) (lf 7584194665))) (node (node (lf 47830836387863) (lf 7379472332187444281368) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 105565196386356) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 1130522266879852612) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023743073) (lf 1071984262045827120) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 7896107269240841109532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 7379481348182792060968) (lf 57727649128457) (lf 57727649128457)) (node (lf 5973286921) (lf 698140415546802196) (lf 5973286921) (lf 5973286921)) (node (lf 16040960235) (lf 140747555733526) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 7084360451406527102992) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 8855392013067104190508) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 972867689868099620) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 130856380121176) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 7084369463003828371480) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1130538760896692312) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 9003074085033454960744) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 6420223629252828135454) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 1130533257969762312) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 1062926485121531916) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020136461) (lf 5829873768000938803216) (lf 3020136461) (lf 3020136461)) (node (lf 7181017131) (lf 8265006128515753967656) (lf 7181017131) (lf 7181017131)) (node (lf 1663115) (lf 1130537656821645332) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 8707908120375079010326) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 8855301925681393827856) (lf 1220629) (lf 1220629)) (node (lf 62125695688721) (lf 7822239238048180518958) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254295) (lf 1130522264866586662) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 747687701855387684) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 6641539521041959993372) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 7896107289032050409536) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 8559928836122088685576) (lf 794717) (lf 794717)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 10847144907794660253702) (lf 9371729702649489375262) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11806492703664571351088) (lf 882790748511567884) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16577798375) (lf 747675606690611214) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 86871082516496) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926403915789) (lf 139649252048936) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783528078) (lf 16845668388) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040943791) (lf 11140530214) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525703317) (lf 131951059927056) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 116559910174766) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 138004279394352) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1153012772662280230) (lf 1040507) (lf 1040507))) (node (node (lf 118757524684948) (lf 9371702679952213475356) (lf 118757524684948) (lf 118757524684948)) (node (lf 1007677) (lf 1572928) (lf 1007677) (lf 1007677)) (node (lf 15101321431) (lf 127552476479496) (lf 15101321431) (lf 15101321431)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 139652339056726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 8560172030501967134728) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 1294366) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503909065) (lf 137998239203342) (lf 15503909065) (lf 15503909065)) (node (lf 128108608430249) (lf 8707908119275567382548) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 8855211853688846254096) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 100067101294636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 16509788278) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 15972810808) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517546404981246148614) (lf 94568200896536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622395033) (lf 1071964473856475204) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358904033) (lf 1153051255569743920) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 116558702215196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 1130493675550572552) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 9395699724) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012101) (lf 747682760227078164) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 8781388851895389683734) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731948684) (lf 98965710602256) (lf 9731948684) (lf 9731948684)) (node (lf 1071961176664260750) (lf 117659287601196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 1130533259848810532) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 129757942218856) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 7896071238244798824472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1130537662458789992) (lf 1827027) (lf 1827027)) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3293521) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499013) (lf 6420241643651337650206) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 1153006725885853704) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 7379400270195359711248) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 7896107275837910876200) (lf 15772000427) (lf 15772000427)) (node (lf 5033730061) (lf 738675561106538518) (lf 5033730061) (lf 5033730061)) (node (lf 13503584177088541573222) (lf 91270471270436) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801155093) (lf 7822320286348798918672) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605713) (lf 9371765740242601426990) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856315822102) (lf 1071947981182058534) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204310421719) (lf 972867685371478052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48932092846089) (lf 86871887822876) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 8265096213702441074752) (lf 35737953558553) (lf 35737953558553)) (node (lf 761885) (lf 8707529810309797806088) (lf 761885) (lf 761885)) (lf 3178773))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005338443943) (lf 8855256897381701435422) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 1130531059214909452) (lf 140750441922748) (lf 140750441922748)) (node (lf 1958119) (lf 82473304375316) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387275) (lf 6420223621556246741008) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651596) (lf 7379481350381815316524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 925793) (lf 1007664) (lf 925793) (lf 925793)) (node (lf 17114718383) (lf 130853024677926) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626117) (lf 139647641436176) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 9371909855430677545006) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 138005084799024) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089087) (lf 8707908129171172032550) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 117661166649416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 140746616209416) (lf 1827031) (lf 1827031)) (lf 3490079)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 34636696838159) (lf 7822239228152575868956) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575901) (lf 1966192) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 8560262102494514708488) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061861) (lf 6641602578033813061672) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 1130522263255973902) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 10066722838) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 6715398548333900709904) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810447) (lf 8855301941074556616748) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 127556503011396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 7084333434206809341976) (lf 87421443301511) (lf 87421443301511)) (node (lf 1098977826827436180) (lf 131953475846196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008925627905540248) (lf 1107993270875504708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304291786976) (lf 1153049056546455608) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 117658213859356) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309039) (lf 137997836484616) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 129751768203276) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 6420151563962208682000) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92919873962120) (lf 7822230227550390878248) (lf 92919873962120) (lf 92919873962120)) (node (lf 15638012041) (lf 137998641856532) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873069) (lf 972859988790083606) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 7822239221555506102288) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 139649520484396) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 1130537657895387172) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 130857722298476) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 8855401025763917086774) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682631073957) (lf 94568603549726) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9371810785588483047582) (lf 10403020812) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 9529851918) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 9371648630159615164432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053937981860438154) (lf 116559507521576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 892941) (lf 882790749182656534) (lf 892941) (lf 892941)) (node (lf 132507192090799) (lf 118758262374436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 9371846788543219826704) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446953) (lf 8855301942174068244526) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881943) (lf 1107976778201088038) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310323383) (lf 1044925280483213348) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028832560988168) (lf 6641584557038233780252) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 9371900858127027437632) (lf 31339638497305) (lf 31339638497305)) (node (lf 123160135106716) (lf 675614714654539784) (lf 123160135106716) (lf 123160135106716)) (lf 3408153))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 7896071241543333707806) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5704851525) (lf 1098963530625744908) (lf 5704851525) (lf 5704851525)) (node (lf 1892519) (lf 107762072190996) (lf 1892519) (lf 1892519))) (node (node (lf 9731956871) (lf 7379454313390888255504) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 95669054717996) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583899665) (lf 13154607172) (lf 7583899665) (lf 7583899665)) (node (lf 7584211053) (lf 13153894448) (lf 7584211053) (lf 7584211053))) (node (node (lf 6641530511650192507012) (lf 86871619387416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 139649654702126) (lf 16308920467) (lf 16308920467)) (node (lf 53332287234073) (lf 118757658394680) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457101795695841518534718) (lf 127550328602672) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302683) (lf 94568469331996) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 139651399532616) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 9445480638052814864392) (lf 1826975) (lf 1826975)) (lf 3260709)))) (node (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 7822284264148849655836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 85221547401228) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9076842994153359736840) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 8855211866882985787432) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 1130534357884059662) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 127553416003606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140957193) (lf 8855220860888101011472) (lf 1140957193) (lf 1140957193)) (node (lf 91277957943850287122169870) (lf 109962706092076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 90170355810340) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 135253084520516) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879239) (lf 6715425574329711493144) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1130533263338471512) (lf 778267) (lf 778267)) (node (lf 141303352131776) (lf 9445777908613570691140) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923201055662084) (lf 1277980) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8523341871) (lf 1130511267736879112) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 738667307924226060) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 7379382255796850196496) (lf 24740957921293) (lf 24740957921293)) (node (lf 127554691580040) (lf 7379517376979811090472) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107668906121) (lf 1130531059751780372) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080994218402152620) (lf 1107967979624464406) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161191059) (lf 9371765723749927010320) (lf 14161191059) (lf 14161191059)) (node (lf 26941189333009) (lf 98967723868206) (lf 26941189333009) (lf 26941189333009)) (node (lf 9002984002601856041108) (lf 137999849750566) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416615604) (lf 140753461313646) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301653) (lf 1245208) (lf 31337759301653) (lf 31337759301653)) (node (lf 1107989974220161174) (lf 1490998) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (lf 3260681))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 7379481342685233922078) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 747682759690207244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986864231) (lf 135249460641806) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 6715326490739862650896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350181) (lf 123156577386536) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663119) (lf 1071941933532561430) (lf 1663119) (lf 1663119)) (node (lf 17114734831) (lf 134151425392676) (lf 17114734831) (lf 17114734831))) (node (node (lf 117108525670547) (lf 8855401004873196158992) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491159056) (lf 8855337970971087274030) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577650899) (lf 107762541953072) (lf 16577650899) (lf 16577650899)) (node (lf 1144050111280234678) (lf 8781695104366632828964) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119307280507017) (lf 7822176177757792567324) (lf 119307280507017) (lf 119307280507017)) (node (lf 11511056563710483300376) (lf 117660629778496) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510338079) (lf 9127198728) (lf 6510338079) (lf 6510338079)) (lf 3391773))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981531652230) (lf 116558836432926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125358554284229) (lf 698140415144149006) (lf 125358554284229) (lf 125358554284229)) (node (lf 13282160193960349040712) (lf 130851816718356) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 92368640737296) (lf 96217938911371) (lf 96217938911371)) (node (lf 846771849111306380) (lf 8855247897879028072492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 16846225512) (lf 5839167571) (lf 5839167571)) (node (lf 8657969263) (lf 15972810800) (lf 8657969263) (lf 8657969263))) (node (node (lf 7822230220957683957892) (lf 7084306412609045069848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 7896071253637961613364) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509781) (lf 130852286480440) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445881521099733975230) (lf 140746078748720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478020865789331144716) (lf 8855220867485170778140) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 1736788) (lf 1564827) (lf 1564827)) (node (lf 8657838175) (lf 1062924286098276360) (lf 8657838175) (lf 8657838175)) (lf 3211559))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 103914386137229) (lf 7379508363183486566428) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 131955757547606) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 1107960283043135496) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 84122371432581) (lf 3260783) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241189) (lf 131951999451166) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761481) (lf 1130494775464869902) (lf 1761481) (lf 1761481)) (node (lf 13282160193960214593576) (lf 972858889278455828) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11745222791) (lf 7084324422609508073488) (lf 11745222791) (lf 11745222791)) (node (lf 1062952877763625100) (lf 7822239236948668891180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 16846323828) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 14496235576) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 7822194189957278826520) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 7822320306140008218676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622493385) (lf 1044942876092203076) (lf 123709622493385) (lf 123709622493385)) (node (lf 70927023743041) (lf 1099005860212703280) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 109961632350236) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 10402988040) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 8264925063722461151272) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028745) (lf 10403086356) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 6125057705276382412822) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 7379508356586416799760) (lf 79724123619464) (lf 79724123619464)) (node (lf 855780147877691534) (lf 116559775957036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007239381) (lf 1130522264732368932) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986896947) (lf 134154915053656) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985488007) (lf 7379517368183718068248) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 105565330604086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 1130533264412213352) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 9445795942803289505896) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 7084306415907579953182) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 1071941932593037320) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 1107962482066325516) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720907) (lf 6198808649475800924176) (lf 86321394720907) (lf 86321394720907)) (node (lf 10994736874783114616842) (lf 8855301938875533361192) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15772246155) (lf 10403102742) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574767) (lf 8781695096670051434518) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465171) (lf 105562780467216) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 7896026214343152943150) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856315822162) (lf 1044926383417786406) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69826975031351) (lf 8560036937906308562980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 7379409283991684235292) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 109964048269376) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321693) (lf 8707502788712033533960) (lf 6510321693) (lf 6510321693)) (lf 3326223))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 10847144912192706764806) (lf 8855247890182446678046) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953567420) (lf 1130511268005314572) (lf 12953567420) (lf 12953567420)) (node (lf 1908967) (lf 8560036925811680657422) (lf 1908967) (lf 1908967))) (node (node (lf 25840603750407) (lf 86871082516496) (lf 25840603750407) (lf 25840603750407)) (node (lf 90671650296583557193433100) (lf 139649252048936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 794697) (lf 11141341222) (lf 794697) (lf 794697)) (node (lf 17114718439) (lf 107763280150566) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190661) (lf 9372026932528314974224) (lf 99516071190661) (lf 99516071190661)) (node (lf 7717953587) (lf 9371900848231422787630) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348821) (lf 138004547862576) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 882796790993584166) (lf 2089211) (lf 2089211))) (node (node (lf 972861642219094152) (lf 6420241642551826022428) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 139650862661696) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 129751499767816) (lf 1843423) (lf 1843423)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 140752589668568) (lf 8707745983091911983112) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174537) (lf 139648580960286) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892567) (lf 882790748645785614) (lf 1892567) (lf 1892567)) (node (lf 132506789388489) (lf 9445777882225291624468) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 94567664025616) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060967) (lf 9371765739143089799212) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369477) (lf 16846340214) (lf 48933972369477) (lf 48933972369477)) (node (lf 8657969257) (lf 16509747256) (lf 8657969257) (lf 8657969257))) (node (node (lf 87421443301523) (lf 94568200896536) (lf 87421443301523) (lf 87421443301523)) (node (lf 846776247694688404) (lf 8855401024664405458996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008925627905638600) (lf 1130534361507938372) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358904001) (lf 1044942872669356088) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 9371900838335818137628) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 747682759421771784) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 107761535320076) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 5829855753602429288464) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402149) (lf 6715425583125804515368) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495625) (lf 1130494775867523092) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 747680004737122326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731948680) (lf 9371756716550672252944) (lf 9731948680) (lf 9731948680)) (node (lf 1071961176664227982) (lf 117659287601196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 1071946881670430756) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 130857453863016) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 8265006119719660945432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 7896161326730020814902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 1130538761970434152) (lf 1827019) (lf 1827019)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3342673) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 6641602572536254922782) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 698136016963354636) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 9076473702282449567758) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 8855139796094808195088) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 8855337967672552390696) (lf 11745452171) (lf 11745452171)) (node (lf 761925) (lf 747682760361295894) (lf 761925) (lf 761925)) (node (lf 13503521126143666995246) (lf 11006246948) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004465157) (lf 8265042144118633463824) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446957) (lf 7379562416274619760686) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384979) (lf 1130534359494672422) (lf 14564384979) (lf 14564384979)) (node (lf 140204310421687) (lf 1044925280483147812) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10330428896601853558792) (lf 9371657643955939688476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 8855392024062220468288) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 9445399573259522048008) (lf 15101305045) (lf 15101305045)) (lf 3162391))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707719) (lf 100066161770526) (lf 100616656707719) (lf 100616656707719)) (node (lf 17181450430) (lf 1130533258238197772) (lf 17181450430) (lf 17181450430)) (node (lf 16040911015) (lf 90169885884436) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 6641584550441164013584) (lf 9731956875) (lf 9731956875)) (node (lf 90673421238059478307602444) (lf 8264925065921484406828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 794641) (lf 2056240) (lf 794641) (lf 794641)) (node (lf 9372026984762366017710) (lf 135251071254566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670533) (lf 7379400274593406222360) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308936883) (lf 131953073193006) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332425) (lf 138005219033136) (lf 53332287332425) (lf 53332287332425)) (node (lf 70927023792239) (lf 9445777892120896274470) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 237595) (lf 7379472334386467536924) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 9371909869724328706120) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 8707601867903835865096) (lf 17114587351) (lf 17114587351)) (lf 3178789)))) (node (node (node (node (lf 80273610948740) (lf 3244337) (lf 80273610948740) (lf 80273610948740)) (node (lf 52228882882575) (lf 100066027552796) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074925) (lf 139654083887216) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 8707836055084459556872) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3277175) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786647049) (lf 7084324435803647606824) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973286981) (lf 1044920335231418382) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 10066788374) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973577) (lf 7084333429808762830864) (lf 1140973577) (lf 1140973577)) (node (lf 34637770711055) (lf 105564659515436) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 1130494776941264932) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 129755526299716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985504407) (lf 7379481339386699038744) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627771322520) (lf 1130538759554515012) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304291786944) (lf 8560262135479863541828) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 9371909845535072895004) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 85221278416904) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 134149814779916) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 6641512492847125954576) (lf 1155085) (lf 1155085)) (node (lf 127554691580068) (lf 8264952085320225423400) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107668906181) (lf 882790749048438804) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 1044917583901753366) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422740499) (lf 8855256889685120040976) (lf 3422740499) (lf 3422740499)) (node (lf 26941189365777) (lf 139649520484396) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406084) (lf 1107975678689460260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 135255768875116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 1108016360619688046) (lf 2056403) (lf 2056403)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284316102788) (lf 94568603549726) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1581121) (lf 16845471756) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 9529917454) (lf 7449944167) (lf 7449944167))) (node (node (lf 702640716170477700) (lf 6198817656675055681552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (node (lf 7315431437) (lf 1130511268676403222) (lf 7315431437) (lf 7315431437)) (node (lf 140203907735783) (lf 127554355527716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 116557896908816) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695639569) (lf 105564793733166) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577667287) (lf 1153012774474874918) (lf 16577667287) (lf 16577667287)) (node (lf 140204310192311) (lf 1062939679261130788) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028832560971784) (lf 6715371533333206204444) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 8265105220901695832128) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 9445408580458776805384) (lf 1826911) (lf 1826911)) (lf 3424537))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531660455) (lf 8855301933377975222302) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953940565910847266820) (lf 1130537656284774412) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 118757188632596) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 7822176171160722800656) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884133) (lf 6715425585324827770924) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096273) (lf 16845930564) (lf 7584096273) (lf 7584096273)) (node (lf 62129856946225) (lf 14496235568) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 6420223625954293252120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1089971177462849682) (lf 7084369478396991160372) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12691792317210438565960) (lf 138003205521464) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304358953199) (lf 129749620293680) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269907) (lf 9371720694350722990108) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 117661971955796) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 74770549178376) (lf 17114587295) (lf 17114587295)) (lf 3309861)))) (node (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 7896071240443822080028) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 10402881584) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 9445777875628221857800) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 94569274638376) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1130537656418992142) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110232232) (lf 129752439291926) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288473613) (lf 95667175669776) (lf 3288473613) (lf 3288473613)) (node (lf 96218744414351) (lf 109962706092076) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771155) (lf 137999715598372) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541484) (lf 140750642741316) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782161559) (lf 7084360455804573614104) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 139650057355316) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 1071975468972752984) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 8707908156658962727000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599102173188) (lf 139648446742556) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8523341855) (lf 1130522262853320712) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 7969732107153134878732) (lf 15906709733) (lf 15906709733))) (node (node (lf 1946296333) (lf 7895891089861657165840) (lf 1946296333) (lf 1946296333)) (node (lf 127554691563656) (lf 100066832859176) (lf 127554691563656) (lf 127554691563656)) (node (lf 1044953874296242312) (lf 1130533258775068692) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957302050988) (lf 1107967979624529942) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12013723795) (lf 7379562399781945344016) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 9371756733043346669614) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002017000365523092) (lf 882796796832153638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416484532) (lf 135256305746036) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 48929945346069) (lf 139648178307096) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107986125593821334) (lf 139650191573046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956932425629850) (lf 6124958618387998687240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293449))) (node (node (node (lf 1171591) (lf 3359067) (lf 1171591) (lf 1171591)) (node (lf 30239724216359) (lf 8855220868584682405918) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806492703664705601592) (lf 137998104920076) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927719) (lf 738668407435853838) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907479523460) (lf 7084261372214724771856) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 131952670539816) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040681615) (lf 1130534358420930582) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735727) (lf 135250937036836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 117657408552976) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645356941328) (lf 109962840309806) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14430134423) (lf 138001863180336) (lf 14430134423) (lf 14430134423)) (node (lf 1112522164304265398) (lf 91263223595046) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280490633) (lf 8855193845887406506012) (lf 119307280490633) (lf 119307280490633)) (node (lf 516157) (lf 9371909865326282195008) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 9127264264) (lf 8523604055) (lf 8523604055)) (lf 3440925))) (node (node (node (lf 92918464454791) (lf 3342697) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 8855401012569777553438) (lf 1384489) (lf 1384489)) (node (lf 116561655931012) (lf 1130485979371716622) (lf 116561655931012) (lf 116561655931012)) (node (lf 13282160193960349040680) (lf 134150351650836) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480971) (lf 9371702673355143708688) (lf 10671480971) (lf 10671480971)) (node (lf 1062952877763674276) (lf 98967589650476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 15838961772) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 16375513136) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957885309060) (lf 8855193843688383250456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 8265006135112823734324) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764553) (lf 138004682096696) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445881521099197104318) (lf 972885277557686320) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164980977407000588) (lf 95667980976156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 139652204838996) (lf 2056383) (lf 2056383)) (node (lf 8657838169) (lf 1152996279987863560) (lf 8657838169) (lf 8657838169)) (lf 3227943))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375405) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 121506572181645) (lf 7896017197248293535772) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 9372026971011221946454) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 1152996279987929096) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061863) (lf 131951999451166) (lf 31339370061863) (lf 31339370061863)) (node (lf 1892553) (lf 85221681004558) (lf 1892553) (lf 1892553)) (node (lf 132506789404873) (lf 1153002877057695764) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745353871) (lf 7379472327789397770256) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 7896026213243641315372) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 16509747227) (lf 16309182611) (lf 16309182611)) (node (lf 8657969261) (lf 15570108472) (lf 8657969261) (lf 8657969261))) (node (node (lf 30238650327059) (lf 7895981166252251250712) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322573461) (lf 8855337974269622157364) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622493337) (lf 1130531062973005892) (lf 123709622493337) (lf 123709622493337)) (node (lf 70927023611969) (lf 1153049056546455600) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 7896161312436369653788) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 16845438984) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 133056612319460) (lf 90169349013516) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 89462576903014139050622984) (lf 8855220874082240544808) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57730333745161) (lf 738675560972320788) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 738672805482364950) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724123619464) (lf 8855247882485865283600) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 9371900847131911159852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237781) (lf 1044925283906158628) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 135254426697816) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 100065759117336) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1071984265065775208) (lf 2056413) (lf 2056413)) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 125906229469349) (lf 92369580261406) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 1130534357481406472) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1062926485121597452) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 6346382602065745772560) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 105564391079976) (lf 11745468587) (lf 11745468587)) (node (lf 614469) (lf 10067337238) (lf 614469) (lf 614469)) (node (lf 69826438324271) (lf 9445777883324803252246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 105562780467216) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055115281) (lf 100067235512366) (lf 26941055115281) (lf 26941055115281)) (node (lf 12617996333166656897046) (lf 1130531060959739942) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13798732086116386390070) (lf 8707610890496253411364) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 48929945329673) (lf 8855148809891132719132) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 109964048269376) (lf 31339772813337) (lf 31339772813337)) (node (lf 761941) (lf 81372987424776) (lf 761941) (lf 761941)) (lf 3440913))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059377319) (lf 9371756724247253647390) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441922748) (lf 972862741059141644) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 1044913185855242254) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448974183116652550) (lf 9371657637358869921808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421238059478307651620) (lf 6715398563727063498796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 925769) (lf 16845684774) (lf 925769) (lf 925769)) (node (lf 140203773452463) (lf 118758396592166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235077) (lf 1179664) (lf 117108257235077) (lf 117108257235077)) (node (lf 11289920813158069854226) (lf 8855401021365870575662) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106603545) (lf 130852286480432) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056435) (lf 1153012772662345766) (lf 2056435) (lf 2056435))) (node (node (lf 118757524684936) (lf 6641602571436743295004) (lf 118757524684936) (lf 118757524684936)) (node (lf 516139) (lf 139650862661696) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 130851011411976) (lf 17114603743) (lf 17114603743)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 990895282651873420) (lf 9371756723147742019612) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575925) (lf 1835104) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 9076680864566774104072) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110512261111941) (lf 3309941) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999399) (lf 139648580960286) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761415) (lf 1130511268139532302) (lf 1761415) (lf 1761415)) (node (lf 132506789388457) (lf 90170020102166) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175854093) (lf 94567664025616) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 7822284272944942678060) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 17181139072) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161841) (lf 17180917816) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615582834835) (lf 9371720692151699734552) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675319574692) (lf 117659824472116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008925627905638552) (lf 1098986071620747332) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358772929) (lf 1153040260453302328) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 8855401011470265925660) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1130494775062216712) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 118756651761676) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 6198790635077291409424) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 7084360464600666636328) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143177) (lf 137998641790996) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 9076545764274534137878) (lf 1941613) (lf 1941613))) (node (node (lf 9731932296) (lf 7084369458605781860368) (lf 9731932296) (lf 9731932296)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1130534359360454692) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 135255500439656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900690) (lf 105563317338136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 116560447045686) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (node (lf 125906229436549) (lf 7084324430306089467934) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 698139315498287116) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 90169483231246) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 109962437656616) (lf 15772016811) (lf 15772016811)) (node (lf 892997) (lf 137998776008726) (lf 892997) (lf 892997)) (node (lf 13503584177088541573166) (lf 11006312484) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46732801187861) (lf 8855337954478412857360) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 7822284274044454305838) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 1098969578946330662) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805995245751) (lf 1062939679261065252) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988180) (lf 6346436651858344083484) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 116561118134336) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 82472499068936) (lf 15101304989) (lf 15101304989)) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 100066161770526) (lf 100617059360903) (lf 100617059360903)) (node (lf 17181450428) (lf 1071941932861472780) (lf 17181450428) (lf 17181450428)) (node (lf 2023655) (lf 9932505108) (lf 2023655) (lf 2023655))) (node (node (lf 87420906365063) (lf 6715371526736136437776) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 8855220876281263800364) (lf 95119232770189) (lf 95119232770189)) (node (lf 925713) (lf 1269816) (lf 925713) (lf 925713)) (node (lf 1974385) (lf 140748629475366) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 8855139800492854706200) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 131953073193006) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 107762541953080) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186634616894) (lf 107756703383600) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 253979) (lf 8855211860285916020764) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 131954818023496) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 7231871349203642138632) (lf 14967038111) (lf 14967038111)) (lf 3195173)))) (node (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 100066027552796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 139654083887216) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 9445705818034183798792) (lf 942183) (lf 942183))) (node (node (lf 110512261243017) (lf 3342711) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128485) (lf 7379472340983537303592) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047028805) (lf 1130531059349127182) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 107762206408726) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3288473615) (lf 7379481334988652527632) (lf 3288473615) (lf 3288473615)) (node (lf 61026049777679) (lf 7822320301741961707564) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 90170355744804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 130855037943876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171548823) (lf 95667712540696) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098981675319459988) (lf 9372026952319524274228) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761931) (lf 1153029267149291588) (lf 761931) (lf 761931)) (node (lf 141304291655872) (lf 8707836088069808390212) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418941878276) (lf 131951865233436) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341879) (lf 137997836550152) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 135249326424076) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 6715299469142098378768) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 98967321215016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 1130511268542185492) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957302051044) (lf 1062931982679670806) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 8855247898978539700270) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117540287063797563540) (lf 1153011674963247140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 140753327095916) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 123157516910646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 1130538762373087342) (lf 1728667) (lf 1728667)) (lf 3211529))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 1026919682362613892) (lf 9371720695450234617886) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 70922862534705) (lf 738675560435449868) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986815079) (lf 118756785979406) (lf 7986815079) (lf 7986815079))) (node (node (lf 774698310208405636) (lf 6346391609265000529936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 117659019165736) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285399777292) (lf 1130531059885998102) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175194343) (lf 129753378816036) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446929) (lf 9371810776238875213870) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564384919) (lf 10402332720) (lf 14564384919) (lf 14564384919)) (node (lf 1144050111280365782) (lf 8707836070477622345764) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84122774184073) (lf 7084306414808068325404) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 8855401031261475225664) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338135) (lf 90169080578056) (lf 6510338135) (lf 6510338135)) (lf 3490073))) (node (node (node (lf 79791760605869320014209030) (lf 3211625) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035923583082487942) (lf 105563719991326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377215173) (lf 1107970729880502284) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 127553281785876) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10671497359) (lf 8855193839290336739344) (lf 10671497359) (lf 10671497359)) (node (lf 130303739076749) (lf 7084360466799689891884) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890682896) (lf 16846094424) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7584211049) (lf 15570108464) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822230220957885309074) (lf 6641584554839210524696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 138004279394360) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358953151) (lf 130849266139184) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269899) (lf 6715398554930970476572) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 9371909876321398472788) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 882780298319101960) (lf 1843297) (lf 1843297)) (lf 3326245)))) (node (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 105563585773596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559197) (lf 698134917183275016) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 8781713103371979554824) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339370061833) (lf 94569274638376) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 1107970730014720014) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 130851950936086) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288473609) (lf 95667175669776) (lf 3288473609) (lf 3288473609)) (node (lf 131403384971407) (lf 9371846803936382615596) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 882795697320525860) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541480) (lf 127557845188696) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488019) (lf 7379508360984463310872) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 7822284278442500816950) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 1130534362850115672) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 9445777919608686968920) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 139648446742556) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 1044920334828765192) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 8707601870102859120652) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020038157) (lf 8855121781696298680336) (lf 3020038157) (lf 3020038157)) (node (lf 3154485291) (lf 100066832859176) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1071941933398343700) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 1153003976569323542) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14161207443) (lf 7822284257551779889168) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622097) (lf 7084369475098456277038) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834291348) (lf 1130511269750145062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 140753998184566) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301641) (lf 139648178307096) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989974220062870) (lf 139650191573046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 639585917098639368) (lf 1810525) (lf 1810525)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 10846928735012546469894) (lf 95668115193886) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 11806492703664705601584) (lf 85221546852364) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7986798631) (lf 7231862345302922264590) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 131952670539816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1826959) (lf 1130538756467507222) (lf 1826959) (lf 1826959)) (node (lf 16175194287) (lf 140748495257636) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657349) (lf 123154966773776) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 7896161322331974303790) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 138003205521456) (lf 16577650839) (lf 16577650839)) (node (lf 1144050110474928310) (lf 882796790993518630) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 84122707067016) (lf 92369446043676) (lf 84122707067016) (lf 84122707067016)) (node (lf 499763) (lf 123158187999296) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 107761266884616) (lf 6376054815) (lf 6376054815)) (lf 3473693))) (node (node (node (lf 110510650499207) (lf 3162479) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663461) (lf 117658348077086) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357748953220) (lf 10403037198) (lf 125357748953220) (lf 125357748953220)) (node (lf 108807456308923179341512744) (lf 135249863294996) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222795) (lf 6420241635954756255760) (lf 11745222795) (lf 11745222795)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 16846258284) (lf 16309199059) (lf 16309199059)) (node (lf 7584210993) (lf 16509747248) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 8855301945472603127860) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441764505) (lf 138005084799032) (lf 119311441764505) (lf 119311441764505)) (node (lf 9408965512754617893054) (lf 1062968266563715120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 95667980976156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (node (lf 12987084341976450695256) (lf 882780298319167496) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p31349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420a41dc0290a2204cc23a818b10761f3644d87cca2270e6c1325111807211fa867c665095e433a887c63d0072442e255847ea08b190488548978cc612bc82243b384ce1d6a1d6c3ad0766102a420c82d112d1ea63d48840a21b199425590838c821a6a03cc65f210501de03b800100f1442e2558694a213007c23a5107a1e61ada882c0f90259440e3ed87e4a0df1384096483da0de20f2880c20502f543fe00f90f0a1fb00f425a8480a1f70c2c13150f988a217d411345538c4a1bb22a7c5530a9e16f287bc30d04c543d635c90f38c4a1ce2878c6370a1e11d2877c4ad20c543b615e8acea1d715fc27e8560a1d3144423a50e78b2a12142c750e58c9614a483247bd90ca1ef2871c1db21c3014c04f50df8cde0efe02b8490877b0ef41fb83bea1bb00b40919094a1b718fc34d50d98e720db436050d7888a3eea86ac1b1035e003407b809aa1a70e74147826520d21a0a3e1c8930f85434631190cf8aae1242866c00d001206aa865c00903591f3e44387cea19312ec0504397848a05c41c9c39707de0e4a863c5cd0bc6181a862c0632009430e0cb85ef0ac143062f2860aa17f17c436d8778a01f113c8074b83970642f6207841115fd06ce0d98e71038e3c120d9c1c5039639d20d7c1b3002206ba85dc3cf2169224644890bb1daa0a6478350bb853a0a9476748919bc6377414d8dd68e8f195c31687230cf621d444d88910e8d42e601b8250a16f10bc2ed846e93470f4c1e283cf134542d64d083d5170142ce8598e751e0a06ec74c50b3a16639c40e18e6aa16707240de8e948e8304dc0b9473d8b9a161430346c18e82187c39e46bd8d82187435e480b9116202a858c2bf063542be3278258a15b148c2de50ab8156034a854c7270e7508a61f983ed0bd208a2853c0fd00294296224844d04f5428e22383b6a14304dc0d6509f8c361874376487d905a21f284ec13702f1426e35186bea13302ac08450978bd616f284ac0ab01ad1d7e3b287968eb71d6c311875ea12719c413d460f8b9a120a306c60f0b421832848c3a9114e207644c881ca11f0bf418282c901a940462269010841f07c4107508d8bd2181a845c0ab01a942260fb81f101a9421e27f872ea10b0b2400a5083873a0992840c44108c941fe079812c911b221c446507d8cda189a83dcfd10f6941e609f854f0a1141de336907580aa09da839c05120a941c603987ef8fde41be44e87b6a0db21e440ac893102941ae13190699fa221d2425c8651095419e44d8810998735fc1be8cc290a322644285065896e418e0198480a0c3189c3b3872b0b79417e3308696917b22f482f8ee904fe3b5282fc29705163b2a45ececd1dee0a1477048b780a6026a456c8bd116e0624456505b8ece416a82ec5e50c0d416e39485bca0b30df431880270479415e317849b0d01415616380b10211414e08e81171c4503762fa84510ef9036606c800b01b93f5e2248fd688df11bc2ff50518eca17b43aa877a8a9307bc21a8181043511be22f846d90da21bc41b422783e6089a0bec5490f5e1f9a0bbc177001a05f2051c46f07da11b2050c0a3001202823d0c03d08f91e7e00387a10f3d413e45088668fab22643ea504d889e1dfa825c64108f5412637c86550d05411e318823aa08b155424850438a4214bc2de5031876a40c218ec0b1063a0422816c001205941061b8840aa07f0da41dc4821a066208281ec013035940ee7d880bf13e11dfe3b2877e9047221c4115039807e005281bc64708f5223e323848290ff226c43f47a98f52223a81ac64f007e11fa819c89d0fdd40c6393875ca05f0f0c4bb47f78272102a3d6c7ad0fed02ce0fb80b2a05b18bc340902b9ffa11d242dc88710b540a61c08b8aa037090400a47e3a0361f8a813c6c3065540963b2827b0cda19c43bf50238ce209e2810c13d0355407e09b81aa9f67173c7d9501d820e0caa80dc8a310cd40660b6815b0029405e0ab8167002940560839013858e0caa106c5d1041940462f981f3020e08a2807c7650be21bac3be500d8ce609ea805c41f08d540263938738a00f227441e50058ce609e2429c8a310a5400e3ed88689013227c404485790de215a800c78d18251ebe3d78854903f215c437881e90b3210443287f48aef15dc41e889d10b13ffe0cb81e69ffb20f444e88769ff70b1c1934ff98cc61a5234fc61b0eb11a7634e861b0d3d3fde20e84649feb0f047f9c3ff065d3fc616383009fb710ac7ed4fef90621f6e44f87da9fdb08fc7f5c42105f53fa62088b1c9fcf13ec2a44fe586d23f8e163842108153f862118fdf82c211827eec20f0416108c0bc4fdb86c20ea27ecc16903d13f5e0f98195044d3f5632584809fa71fb47e8c89b0ff13f3e7da83dc907322ac22d87b38f6620e27e6c19903cd203e445880e901b228c4064fcb826e00527e4c1f304513f1e27e85389f8b07bc1ab842f08be08747e1c82f1f83228c3f14fbf91521fae43787ea9143228c4504fbd88ca0fbc1dc4fbb883611927dcc42105f93ede22f8fb59142228c4174fb3884a083a3d8c42d082607b4199845f017620dc10087b10fc13ec606180bd121908360f881630419118e312862103e6089c0cb81950eb911860f8820c87bb118c1ee84609f5f07b42e2841303fd3eb60f785db085e086a7d5c09703d13ea61e5842b08c13e9e35684050b79) (ReplayFast.packedGroup 6 0x12b48cb8ed0a35720042598ed4a353124c2568ed91da23a3c32a862f03ae39b48d3c8491ffa19ea713c08d0126015424984ad0ce63b6476882770caa18bc183867b10ee21d480387c109a221240738e271cda029400a815301a94696222846a8d0b1a1472749b9937215ac60146859d9620042598684914714d40bc47c38886228a342c7c31002124c76686851da9468e330863d0e261a5a8d0c28b0d09467e31e8696a33b13ac4b0519b8896102a8ccc3f1041d454e0279152a32f134471351958b9a14da7adce5d0e1e3d6a342ce5d0e1e3f4434251938e561d728c8c5f51f91212e27b884b0d05463e04f918b805a04aa400d18b100146360ae8140a2ff18dc23a4801a302200472748878a561202400c80122fe015c8c38886a317015444f47a38f46039a8c1c5ad0c1545fe02b889d0922186c8c1803308fd3d4e331869a9d570a847664ea989c63a9e05780d49d4b0dac0a048879d4a012c76a8ecb1db2221c7664ea59d523a94755917f1d4d3d2636f869c9e8b1c5c34a4f43855e015404e47c39e8a3d4c7a1828b1e911e8e3e187a2a31316b4303468590ea1a0e34286110d053f562f482248a6714cc7ea51858c3611fa8c0c0571139438e0198e60a0d317d41154ff5888e3fd2815c3ff07813f6e2f982249003014c44e8801001a014c7d3805303b63f6c7674f5ba0d221327a0c84d0c5e00a4815480180a622744004e618c8211fa72fc4c309c52006029918103b6438c04d810b230a200272ec04d06161964131480184fa124444f91870ca6186c2c985f708fe200472e8e611cbe3d6c42684f71097212c43d48018bee09f44008f5b09ee209c43c8ed11daa2136317867e90033d347a08f51009a1bdc18b84f704c6200442651878cd612428c2c0530922186c23f91839daa125c768518180a6124444f866b22fa3b347278ed51d963b648bfc04d110d45f676a84a11da53d6e38786ff1eb53f6e7698ed509423f6a8bdc64708fd3f6e2489133113e19ac7278ed51d963b747ed8ed8a2f304dc7d3516d898600528b0d1450d3945760628014a28b1e44051513b8bd23f22890c5cf0415435638b869c9e8b43547a682871e89435614782a11e81434e82e85e522dd42ee3368276a14b16442c9906b8b9a43027eec5f308a23f227edc04d0dee22527d3c1ad03621124451c5f31f91227e3398490913b1994248483b837a20ea44dc4ad22d9226602c90d4912b1964869489383e23f72445c62b2275221e32c906a90e719648b0486f83e642922a9c6690aa521b63b48fa690cb01148a248618092448242fc455217507fe0f681fe842f07bc10b421d83de0872100c1ed0401080e0f6820283f707b40fd41fd83da07f242ec3c31fb508860f78220843707bc10d421983de08623b9c7630ee51dbe3b1876e8ee31d8c3b8484989364572416c86f10d91f5e43787d68f5720b43d547c5905a1f123dfc82d0f7d1e9e43287a6908b222c42248039116200a3e4c88b0f91206644c8818900b227c40247a5913e1e9240bc8a3102d206e451881a86cf221c1b34829910e2252413c89310910b1644e82c48f3b226c3ce461990e618622cfc8610b3d205e42e859e900b217c2cf43eb90520faa3d2c82707d50d9e40b8366858b201416240078f4a001a3d1c7a3000d1e763ce80068f4f1e9c00347ab8f56001a87ac64521e91ae631286b8a0cf07c4833508d8b9e42328bbc57b218d434603090d0a10f1d9c84350bf8eca42fa82cc29b20b145d62208ff6863b016c18e4fb383e23eca0a0c1f502811cbe3b3872e8ef31d943bc477b8eca1dea3bec7650ef908260f88208841707c4105421183e20842356c7690d5908960f98224845707cc115422383e6088a811c05f204544f62f8913ca26719bc89950518896414206ec76501b94036031900ca2e7063400a517181d20052420c49b1081457e30986cc870f19648af8264860b0e1c20542ff85fe0fc4182516f8b4a138a8b6c0330c9611fa431c6df0e3520ae2cf83eb1056218a8b5c6cd0c2619f28b4c2f908154576014915c81a7004c06951678962155486f51658c8e44427f2c4471fc91f863f083eb105721bc415516386ee05e2400c82d100144ee150913aa2a70a3c8a9506b85164124186906aa2a319a48a848418052415c7fe915c8fa31d2442087d0a2c30a3c03c915fa0d21a02811c3b5204542968528222909f227c427515d8c5e43a28adcfef08b1456609d85bc8aa7154c3ab50ad8a6242b28abc31704c545563168680a2a7196488951518eea1d5a086c10d00e5453e02f83b5212545363229008a297006c0e38074a29303fc00a51478a8a21562cf8855113221828a2c6592241450e31786550df219fa8a0c6a30d6d21f63df887d0cfd44fe43e87bea27b1bac826513b8e0a19fa89cc83d00e944de09981bd031544d683d806ea19f0184867451f8a3e16f226fc4df0b7944ce030855f092144c601e847ea25f18dc28a87328f83226c3e048839126220a896c7f906b144ae0ee802f013d43f632090fca253029407351278f1644962f3860aa1fb14ac87e4825914620941f550458cca4112891c4450f1a11aa890c28921f5447e2f28604a23b1c9c3ab511b8c7a1a8c38986baa233077488bc02f013544560eb809e8a7f00bc04c453b8a76168c29f50678ba2082a3fcd0670ff1420e33382af0972)) (q (ReplayFast.packedGroup 6 0x16742638516865b1bac194c32d07f20ca2976c16320cd4b2621192c8a5d703e436f832aa5d30afc17552e784ce0ef296ec78b0dba4b72972cb8907862eaa971c1630a6d4b863c090c0a5bf190c12c52dd889e1df296dc5cf1fc14b663c8860c8c13178c30452d78a0a050296ac02f013908862f0843d0e8a0882234c41b08d14b4e02d8272a5a344cc44f83b8a59f1b14966c43d0bc21dc2965c4c301654b260b08208a58f11047dd52218b9e4172813c5cf204d44963969220844306243b98fbf0441409e3c7912487bf037c81343a587be0e92962c5cf2181493e2e6924ea587099c19352c18dbe03e427152bf8bc6182a953c4c3254d4af63a6875325771ad43598626a57310c43b752b7887e119295ac0f906494a2621280cf0412054c0af807b0122421494452b38db61c72954c0cd25514ac616380f90dd6113c19552af847e0e32956c6670d294aae3628770a553031c00a52a781da02ca952c23f05654a8e30686070bce1e52950c64709014a7e3a1817f07794a7613683b6a533173c94c529b8f16183294ccfb308c200d4064815300294a5e40e87e6a52b173c23052938dba113c193805b06554a2e212928aa52322843b8528f8a020502946c26f01e20c92945c5cf24954a26067820906020bec0af9284a50f0bec942c64904ad4a0e04081e6a50308fc1c7527f883a497a93ec48d0c4d49ee12e83a6a4f3178c2c18608a4ef160c82e52758b9a161c82e52438c3e490a939c5cf0f224302938c5e91fad494e2269252a4df10f43b78fbf043949b63a28c02a4d7051c0ff526987fe0bf2933c46524cb0fe417e5263888a1e3c235526182de118292fc44108d54976220832aa4b714742de52598e8a1dba927c5e3249d495e20a85c7018649560a78202a4a703d489d52518b9a1822927c57b0c1109d6333827490af215c454524d8c9a094a925c0cf041d1f4e3ed87d2a4930bec16586b6a48f00f48bd52458c8a1cec921c6250d6d490629686c0a47f00ec128523d82fe1d0c1dd523b84ce0c9291cc64304a548de2e7820e8fd31f243f452358c76477a919c1d7214148c61498858a45f190c916c03104a948ae8c084b3033a027a8c0c4b3230148a6368837f07ad489e022811300dd48960e291dd0fde01da42cc02b0da221648784fcb80b23f2a911d1df023241c2910c13906e9203e00e811920e248221f5c11b00ed0c6e32c8049236209941b084330636203c1f5521f8cb218c4387867ea43b21ec33f517f8a2a45fa85dc05b2175486e3de887b0cb21a0218ac03522ba05ea188c631003a196402287b70f6a40cc7e89047047a21948d8826506c210541888315104a201c1755219803612748745217806e095290ac37d046d47fe32791fea4270a5431c838300de48463f7823ca2c718ec8b143db88ae0f6a880c0352201483e13b8fe504f148363878682a28f175c27d9146a41700e423e48878952221a904c63123bd481e327803f0905481621f8fbaa3971ef48e5487d8c6221f2354c6a905a5480e00f8074a39b18c432a86f9239a477a086c019008a0432900c5570952227a8ffc03f090147f600c865502361bdc43ec87d00e515462a8854d0b7947ee0e58076a3f30bbc20551f78a561e828fac63b21d147ce31d823b05aa4252299c03d0a6547c616e8358a38b0ab48e251ef8c82442a26fc4db09bd43de32e90f68da30dfc8f746cf8c7e1a5230ac6cf0c2a1b428f7c639047947b61be8ab090430da41dd43d790420f5a8f5c66523d312bc34d51e780be47128f2c67304ed478e02a809e916f076c45b51e1884608228efc02305ba08ea8eec02906fa08f2889c04f2225167e428859ea3b70da48ecc447077541b61ac906d0d05475e2d08560a3ab190c8e9c4b30cca1a6a8e8c1910281473e3218254a39b40cc43b867ea39721ec341509789fa425a2d5c5ab0c0d1eb6015863b21d20df442187ad0479471e14b849b238d3d163308f44a3930b7448651c78c7608ec42c8474a38b199c32191c384f209dc12b8fe504a9470620e8465237f0fe418051bd8c9e09528d3c62f234d46ee0188250a373015c259809ca36f17cc11351b5805618c433f8877206608ec8d9c2d521b9458e0158475047a142c8b14f5b8cb23d6a8d8c6590522098a8d7c67301f209da8d6c95d12be15944aa51ab8cda09ea8d4c13722e2428285dc3232175465e00a819f021145e61338107035d40c622483ba8a4f141c39681408a3f149c28f4e4f8ce240c2001c0031c9d1a1617986a70d093d4621f84669db3202c1f54ed78e1e1bdc7a84e8f86d20e32736c67104ed389e2b5895c917f0b3c31348ad86560ffc16680150282212e2d585b309c5200631086b68007000c8d74685815a0b4a001d1ab1d9a1c3c08b86851002124c713800309ee209c43c868305423b3a001c4ad0ce6015442590c504ee111c1cc870f022e3b4400186df1371000e31783070926465c76c832b005a1954166867b002a21dc43a8131200e1f043e688491cda45e4747804b01ce000c23a856f2359212e387811700aa124c13e8095109609f438781170bfa3b447678edf0d0621dc80388491cda133c8bc8ed710de3a3c0e188bf115a1c541338ed9061e22ca713c68500aa19cc4008ecd012e09dc049870f022e389c36f89609c4f025c8d4804b1c4d46be40084b11da546b62b2818aa32f) (ReplayFast.packedGroup 6 0x2c7c81c84ab05f630a416e8aea963f0fac60f480f8032307c67481f503ee4c8c365d03907d7134461c401999d207d40fb801905124c8c62d90390c250066674811f18424cfc31e840503ea0fcc0fb801918b601241f5880f166e01cc3da8fd121ee1b2c637480f87d6006462d804919d2047c0fa81f720722c7c4078c6f00e641ec87b43eb8032316c674811f184207d40fb84990946318c6339039163e43f4867880f18de313c62881b90d31006600c8c210cca0faa58fcc21187e4cfa1f5c4930b7610142d883fb03ee07cc11b832707d6138a3cfcd1f0dfe47c234cc049226a43da11bd33f0c7a10140fa83f303ee1a8c38986bb0d32406c17d401999d2047c610933f0c7a10140fa83f303ee08dc00c86cb8d461c4c35d82fb002a09048d140198032184c02480730f6a3f4487b84d11b15184e2688d3c846f33a408f8c21267e10140fa83f30b620fec0fb903909560bec61f82370092011c6a58d13199a1bfc16e913316321dfc6a98719163e1db46aa423783ee07d481c801900e61ed43dc887f102a209c11b8d4b1a261bfc16e922309ee0d7458c86130c221c6436587871aa908de00c80730f6a3f443db903303ee07d481c81f121ee34b416e823713da005401e8cbf028a02e43cf4c3f8e264112610c10d19d210140fa83f303ee31a461f8d4502320a246108da709a2361481c82fb1a4e0adc16e933d11d130860248289023200640fa81f70dfe0c3487b87fd0ffe20543de835900e60b7424c8d272072361260dc12511d52cde00c801f18c526261f983fb08c9246e48d896f120a0cdc4a1496f86660d04485491b91fe246c1a6891492b70a5414f8d1a901f007400c8c568e7f00ec977410da67e1cfc351810d080a07d41f981f70e82191c81c82fb0d7d1cfe08681f503ee1cfc81c8741894a125c61c473f821a33a40fb81f3094a307c6228c290df20b7414b9209023a1fc440a932d06b2308418383eb825e0422037c03b196a046400c8d8b080a07c41fd832b191a029c022830f154e27ec1228b37028a051c3cf87b700dd04360868ce9184a0a8c3a0933f03d6047c1f58c1b18ce1c3c9af8c570c6200749b187b70f721ef4803882710f619fc32a865718de36d42aa91870952138463184f7025211d42e084c7228e256a1f5c80f267e1924086914103ee07d440790390e8232446748c25023e203c38781f703ea005401d9039045a0434151933f03e2134465a8d8b07d6195433f862d1b1e41244b7873f025e23da39fc649048a090435d86250c421cfc2c4897d8afe12424b7c97d12de09040618988a09306dc0dc936899b74d4c669480f99d230943a08ce119b6203a086cc25267e33a43a0936503ea07dc086880f1a4640e4648c4d11b01203e151880f239a01146ce84e11921043699f8ce90e8230949b28cdb19c24cfc6748c250e824d94086811f19b60a8c0fa81f72072005401d84d11b1632d41f59048a6d7189435f43eb803221ec3de83eb268606dc9b4d35326d10436377811f0546472c086536983ea07dc665903926cf1344669410d80320fac0868073036e011c9a9936699b70a8c904880f239a1fd402280470f7a0fac0db935319b64d9e2708c7aa6cb047c37782a318ce4d7c62b801d26c61ef443d86ef05461a0a9b1d35700e606dc0239362a6bf0a8c0fa81f70c9240e400a8c63002e00ec627935f26ae4d0c0db9363a6a631429afc7b70f7a401c43d917f228621346398c6f0cae19643518c7718b61c9c83e535b852e48223a0cce903ea07dc9ad8741183e30e481c8c29052e4824819887703ee07d481c8c29052e48323a0ccf319d20a8c0fa81f103ee40e49af8c570c620074906887710f640cc3de823d26ae0ddc0db81c1038e3144627803d0e814d7e9af81f703ea40e415193610f7a21ec906536187d6072c68d535f85464824819935c9b6b0a8c63b8d35101e47340228db509c2327a9adcce919de0a849ad935d90ee48329adc2a103ea07dc803903310921c3c341887b0f7a4d6460f8c23246a30a401d8014a6b3072c9abc11f00ed4d56351907ca6a707d40f9855703594d4620283f321ea1b049a7c24b05f54d3614681cb00e94d2e31086bea69318f49a3c7130d294d16378867ca67f4cfc67e5343808e06e403753418a520e5299fc4d318a54cf62708128a6770a4c61a5339a066204a99bd337007e00cc6145337987200c468f53358932362a999c49918c54cc60e28d1aa65f176c1f0532d861e043c1ac532b8cce09da3fcc30d0cba01241ac87f904c54ca62aa83baa64f34f41858c8ca64b10bc22e5323a64609fc14a8c2ca647344c1448c28a6434c8414b828b1a254c86693827f1a894c7e25684ab056d4c760fa81f700294c6e0c18218a633030c100531782d2079298ac56d12a14c4e32386450a694c4640e8832a61f171493541a78342069c00a52ef87164bba986c2cd065506a622485ef0352089a985c5d70bb22f72984c5c525fd4c1e224819504454c162f7819704494c0e2f78197044d4c0622481a50445400e2e292ff200617fa3f1c5b30b5a15821f0c21d05db1f8c2ff42e985da0f8417452ff883202ec10052fd84ce0ca297dc61b0c421afc38d451989f6159c28c52f9a1b20e3297bc16107254bd62d085a525814ba6208833325d14bce6f68f5905223d1a978c091025d4bbe32682588b3b))) (q (q (ReplayFast.packedGroup 6 0x6fc1cd922720f6097a610c40507e607c40fb80d501b200dc17e4c1f83ea07dc0318014963f00d406d4af98c7600ac838823a95d70a940df807693b30a0c039487d8506129432c887c933f178410e49959f861172483c06323c924064188458918f1294318829d23f92316405883491633ec44674811902234e41518d4490230a241488d608f5716ec2d884e28f3f4d6c3b6d33906b111c6186912d21ed0fae265881687b300646748c53021e046463f80511849006600c83eb0eda33a420281f507e607c420081f718a604741ec82af05560bec00a802f010e023c045838d118a1e7c24b8471196a231c458814712010f6667487ab267e0fac00c876d07b219b48d1827718a6047420281f507e607dc00a803105f6241c268803103e211c44ca8811152d241e38784970dbe11c44ca8a9a8f574cfc00c876d07b2468c629879f89a236121ecc01907d61db467481f503e21eac1ec827d05561e7c62b8c6918de318c62f802b0c62125c8a18877200e40cc23a823d20b2142c1bb8c4f005e05ea3cfcce900320fac3d583d9023a0aac3b685bb03ea16c40fb81f3002a021c2718109060e1e7a1ecc01903ea07dc1ec8ce900320fac3d5876d263a005c01791e5060e241c08e879f89a2361468f8d8b132a1e7c99c935a920f31a46318497120d26566c282971a3d241e0f88c5718d231bc627863b052e1c3c32a8f412286144443b8c67206612c411e814f13b11eae00c83eb267e18f41578667132911c62388c6287d70064674933f080a0fcc1fd81f703e60fac17d8907133e2bac19381090f5609f4990863d23a52656259869a8f57042c4ca87ab18a526564ca931c95d71384483499f920e33a4270896d99ca0c346804907803233a4483896d0eda13449934983992a0c2c6a2496d99d2241c08e83fb080a0c941f983eb05f6006499f81f503ee1db44b6801513064c844ca82dd1a3e125c693499591fe021c54849838b7616c44c1496d99d2241c08e83fb080a0c941f983eb05f6006499f85bb03ea07c42d881f7002a25b49908983a236138a4b6c811118a021c5514907880a0fcc1f582fb003233a499f85bb03ea16c40fb8c5b189a315c13f84e3002a00cc631890722363d6c634490798c6446c24b8c68918b232c06189069023023c04488c5018623a23b6c1f503ee1db23d5c2dd19c11db6019801488e30b7468f43eb83ee07d400c83d98062005211bc40507f607dc0f9810909c20c9a10fc37f1525043635187130d6d01be33386968033043467c8019267e10141f9863d00de1a8c38991a3055a30e2037d33f0c7a0064339806f092611c400c821f00de08dc67483f307f6119c1f583fb0b621df42dd84e30ce6047c99a835d112e1b2c13d80f9093235bc6cb8d9308ae1db44a4435d894612646c04237a666307a037c21f003233a499f83f30b620fec2d48237095e0d7403786ef0e321a4c233860523ca0c1c1ec8c5f18ce31e414f84570bfa2b0a1ecc2d919220a7c08f81cb26ae1ee440a835b08ae13446cb42d989a235ba037c35d046e12bc2d4821f03ee07d400a801719d24cfc2db806f18be318c633829f26b21edc80390f118e64d4492281710a6d01be674835d023e087c0fb81f50032005499f84d11b1635bc37f829f05b20ab403791af11ed0b6620283f305b10d7610f8b1e85b30bec35e4237843e2c7c2d885bb09c60064674811f046e0ab4408829f19dd08de674821f080a0fcc17d8b1b18a60b742688d1e843f4cfc0fb81f50032005467485bb080a0fcc0f885b1080240e4255803d05f6138c11b811f06ba1eac1c6821f2266079416c898305ba329c99880c312d9087e4ad881107e610041c6889f0b620fec2db877f0ac205fc10f900d0732067416c898305ba348c9b08ca71a361eec9988823132a0ccc1ec498383e227b457c8983028e204e65c81cb19610b661f98401071a315c6278c5f038a0df44cf421f83e6037c0f581f101f2099c46f88cb120e24944a98931082e0d843b1843d0bc20b6410f4811a3ca203e07c88f28f5707dc0fa8015007a12ac81c85b107f6225c3bf81f301be19cc0f583f303e210041c686cb04f603e446f88cb120e24944a98931082e0d843b1843d0bc2087416cc7e50f4a0b5c16c8c5686bb33a499f801907e610140fb81f520720bec11b811f0956227c2a08015007a005c1ae8c57189e128c14a8c67112e433c63b8c51008e04cc0dc93430f6a1f340c5839f18bd0d762d885bb09c612ac44f81f703ea005401e903907e61004251835d201a0e343658d23197235cc16e81c506fa26040ce81e48d970fec2008897219e0eea1aec1f703ea40e407c835d239234b21aec307095607dc0fa8015007a40e431e80170ce607c42d883fb0dfe243416e8d23194e225c867877f1a6a332c023813306ba1db469b84718e321a521aec61511a6222405b87aa846f07dc0fa8015007a40e42388017183e311499b811d0dfe0b748868c2307e6100413e8c35071a48541be87f115f6205438c835d08ae312a00ccce903ea07dc00c8c1f185a04744078237188a0c3432e86ff163e40e4614802305ba0d644098811206621fc8af823a846f1b2c2498c210cca08da365c019183e07d40fb86cb267e308457587130d4618f420283f318730bec35d4aeb803230b460f8c2119d210140fa83f307f607dc1938c45061a) (ReplayFast.packedGroup 6 0x86a629c3f918a30fb417e460589c616943024c4f88460832626c5df0306086a625c0f7024d30d62f98c1d81ee3f2260dc5ff209e1dba59bc5651fcd260e223923a92db17d4228877a92b7065422483b6929b1b6c06e494b87fe0fbc11f82fc924b1084934838e9197232c27148df817a0802465c05d213121f611f82bc909b1144834482b806e0bdc12c48238c8a4d52409c64905ea0952408d0072066458a3dfc4b321c51eae015863b08e91d06029813703ae06c2365c6cb0e820a8c1488e628e83399c1448e648d9736f46df828b1b85197e0c1818514d9184e554833f158d16de0fa81f7063516c62aa875a8803191488343db870608f21c3c39b070d0f6602c81b486bb014461a40179056005a16cc2b50139005e00b8c24846f00ac31d823a8087017411b4017802e07d40fb804303d7017400a40438086124c67e81eb0cca18f49a387aa8087005c0fb81f5002a0b640f58cfd221e005c60f8ce9102207c40fb804307b2260c1ae43d98cca18f438984890d290d7608f835d03e207dc6968d8b18a62be21aec1f103ee1bfc62984711a262be469e42d9802e33a400c804319fa07ac31e8c1f00c201748858b3705b2316c6288c4d1846317a16cc61305b24d9c61184d1191904361568c28802f33a40048019007207ac67e840507f619941ec825b002e225c86784af26920c9c086849919e5043620083fb04b60f044b68d09198a0e8c5a040178092199401b80350072005c0048cfd0c7a20441ae83db021a329c08f807315f21ed416a8fd121ee446c65f410d80720d740248037002e204467e85b10f6e1ed48038fd121ee047c08692191a46367457c82d52235043601b8cfd0c76043469645b1823e01ca086c63d02190f6e1ae8049102233f465a8d1f1b021d0408f914b0d32484c3da8d8b1b1e3f4435186270e4e364c32f886109c232321ecc11f19fa07ac0048019016a00d401b83d919ca1b2c01c801710221efc42681c700ee1edc3dd90072066208c1ed8d6f23ea346a1edc009003200e401a803707e610041c685b70b5214dc00b8cfd07b6347c288917f1a6216c438c92448b630fcc2d883fb0b52119c3028d3708ae17f45e543db902233f41be8813242a1b4416a8d8f10ca0f6c6cb48658e3243d2426cd811a4635cc421c63b2449204e31d91dc8f7f002400c803519491b2e33280090b760fcc2d883fb0802225c25793490efe138c1c686cb01be403407c811f03e607c44a988cb11be24942f0843d082e08743f287db040207ec2e285c9028e25344a5858711750f6624c8009003200d401c8cb50e82047c1ec4741838e1efc6c043d98012006401c8035196a07ac249801710220d7444e8541112e433c6c98cd3008e4d0c09987b50f9a062c1cf8d6e83d7019467e83d903d6124c8b2874119f11efe0db81b919b50c6e01b801483d707ac67c4311822601ca0f5c3d91022306c4328039006a00dc0f5831119d21c3c18d84e10f7e18bc40991431a5a32fc9128d7a9027002443b887b200e40cc3de847500e601dc02381b71086328c9a988129087256c99847bf9a3e32d43188d8b0caa19fc43b903320b235ba18dc70f00720c4401b8035102233f43df8d1f196a3234318804500e61edc3de903310f608f433f83830cae19546c78d930636362a3dfc70f00720c4401b803500ca204467e81f10f7e04b406c82d510861edc3de903310f6411c8a1884d194e195c8bf887c908701cc0228c7e8f7f07cc42190070f7e21dc0398077109a011402381b70cae31ec64f83b52199256e0a5823c90fb34b469a8d3106371a8c393864520f90c4640881f10216047c08a8d5b190e13846b386550dee213443b903318ae03620f5c865001207ac085811f022a08dc64341eb87b2219401a8009183620440f5807300ee012402381b7195633349a981c71a8107ae1ec8865006e00d401c8c1b016a20443de887b18960c4402481ea86231ef443d87b7200e204467e8d391a7a256c655870f0d4619ac8bf884d1a9e195c3228d530e4e189a0f5c63110221edc819823d208e10543de887b0f6a3f440f5921f10fa46c460e86f7057e0c4418d4c4b9a3e345c689862f0e1e196433f4865983e306c1ec881103e207dc06d908905aa042c43290470fea1ef4039804919c92196844810b19fa07dc0f880db05ee0b5460f88111a2e344c387804908e201cc69687b51fa221946254c1b87b2204467e81f103ee000400b801d1836307c08f870f01b60b5417b8d1308e2313c8d08c4b89c2312a62bc81119fa0b5417b90471a2d306e0f881f71835314e16a80da989f07c40fb89831a59312e0f881f71306320a60dc017003a345c4c1c2f701b5256e6a28d4b228634f21ecc0650032018c15d801907b20194408895b183635824adc01900ba018c1ec80651022256c4c18c1b894a0174244812911e5256e1fd801900ba1014031832507b2019460d481199fa09f44ad8c4f1022312c6148063003130e6249903492b719944ad827d1852006431e84890d3530c631e91e8985300dc61c495b9056256c618933b1851256e629895b1a2d314e14c82951aad1ea63d4912e989f20ac6124c4b99c20a7467c4c45833a078a61fc1d7013130e632482f704a930d60918018905720ac004802d003130b631e91ea9057015c98e4215907a452a109c213042a20aa611c2890616)) (q (ReplayFast.packedGroup 6 0x422a9b1d389005a4d8a9d7c1931fb54eb62e48413275705240ff53a9823e37729d3c6e904f20c929d2c483240e00e417d53a38842092c9ab536d8842092c9b653a18cda1bb293dc74302fe49ea9cfc6df065137be1438deea73b0c647ed539ba576443c31353998f26028a9cbc781014549be21e85e124de4b329cac6eb227a19c487d4fbf887a3efa9c9c369076d4e4611380591f914e3e210816b01a208229c6c099271200bc104538b9dc2394c18b8efaa71300b404c537b88424dea9c3d34700a606aa9c2c6890c4d417e82f86970cc7198c3bf5383a0aa42641805381871a4dfe1ff82faa6fb00b404d537b849a18fc1c753798ce2016c13b5377914a320a9bac05101324dce0058108a6bf177c21e8c83031249ba765c43926bd0a061408299051a3b2a140cdd90502375a8b6d16d051e0a346f1516d9dd20a946ec495b832a4dcc4ad422b8be60c6411584e3032645b2993c5f3044e4c9c7e45373877619c413b805b04454dc6210824b02d60e32760cf8f1d8206fc70b536f80a606c29b6c02d05f53efe16383251ff6037c3618fbf133d4da61268924a6cf00340d8536580aa09e29b1c00f01a94d8615e82b500aa424a8d5c05523554d7e3628e651f7f3efc966529d834a4a7280ec2c720394d662268fe298d31ad4634501d889a40729abc0d105f53f9e2b38fe69b2f17446cb53538bd6112c3aa933ca6a317842a4534d88560f2c22e517f8bea11448bf534786d604dc1c6534387fe0e5299fc7550efd4cf636d877ea03b1b7c80e4fb19f6238a299dc3191f914cde8ad81faa66b065c0f153338bd6227a998c7430d861dca6aac4211aaa0e32996c23f05fd4c9e0c68318859f0b3c887532387f21dfa990c4c10dc21ab2974c8c525d14c6e8de88dea63344f487d8671064d4bbe122838ca5c709141c946f19e123c2c3788f06a44b1b6c91252d38826237a95ec7971e014aae01c8536a533014402c81e0a5130ffc87d52818f363c026c5cd8b115549ee646926f9f7e086a91ecc8d247a086a935c7db06964982934c16906d6429a930c83108bd49661388ffa87bf4b341ef899ea497065c63c50158dd64052922c5bf1fc148ee3b482cb081539962f08e64a2e7064c8b9523380a20272917c03701ad429e0c6928e8633040c853425d9036203412e83c9063148962f8877ca447226c29b521f887208728a4c105229148560fa836b1fc5484e2b181e6a28f04048a3452788460dac0ac81410722149c2808738a4130ad402a82bca403091400a51fd81c210e46bd51f59caa4b4c77151f1a5d247ae40587de8cf7220c43c867a863349ec1f48318a3cf092c84551e5a132002484a430388421ad41268302a3bb017c13b51d38bea3f5a8e6c1f70b76138c2448108a3931ce41c851c782b205ac00a51bd9fde117a8d8c19518f146be7e1845e9b1f1a4c6c751a38d1a364a8d0c6af184146467e1821c9e8314547a0517fa04a016c8c8515f87fe0fc420288bea2970ffc1f8838ea28f03ec00a513582aa0052897c36d0e5d1ea63d48cf2a25b0e3c1c8803b04a91f5e3eb8836a02b113c80a510f89821ab2885c36b0029441e7f1836d0c4d364e3a98d92a1ff09a40808328a1f70c9c844832aa1eb19bc3ae50e98eca41342de866f0e56156c3ae50e3807212f2857c46120fa083a45fc8bf0815422602d8278a0fb00d406b5071841e118401a9094a0d31b6c2f8844b257a1dfa829c23f056d413e8298e290222394a824c05b056d40e682a90991fd940c608d8e289eb7113c8094e6786da102a732c0e10439398e30f861b0eb9397620582cb0c4d393e7e184589b8700e42414dbf802606c26dec5f10ef136d602a82729b4f02c41694d9d8bea11443bf4d9782de08426c9c74d0c4d32462e88c909b1f099c04b82ba9b171ecc22e4d818dba36026c2c58925c53606349871a9af7177c10e4d73885e08726b7c4490815359e2118ce49ac306242ef821a9ab732fc12a80310979355e1ea83dc9aab0ffc1814d5386d240c26a7c42308c1352e04b887c9a8b17ac2714c698842093436cc2c705f91b4e36986d90c4d308e63492888c0b1794302469985121a622cec0491845165e2cb859c9a8301249a64d3d8056471a69cc2ad23cd34de24b8f5a9a6b10ec9554b378bae2cda1edc63907b525be19f896e9a63177c98d4d2d80364d0a693c5e124dd348e20b926a9a3f10849404d1b804e485268bc297239900a601490e89a27013487d4ca78832329a646c5e11919320e21b8c829a0301849a94cf9893a43fa679c02922fd33be029923299d310949254ce58ba24982670c5591c9d221e01e888699b701849004cd385163972666c4432275332e20f820c98f317cc63c482b8c9220aa65fc03f237932e6158922e913f018c44f4cb5807e42ba655c43d1f8222846554cb188864c0a655c5e1191a086c3a1817f0ac11b9e22786e704d63fea653c5cb2631328e2e5915b2631327e2e5845d1fde4c6264ad03522ca0bea648c461041e02ac80c416d82da0842646c43d0edd321e13390a29907177492c4c7f8b924bfa63dc5e11f82228410d839f0edd237e2e588de98f31134083822a98ef19bc2ad849098e71e1c2ec85fe98df109494c4c69819e4b22633c26b0db23fea631c5f108a203dc3bf91331099317e3cd900e98b71e6c06e4c578bae17142ff417d82fa) (q (ReplayFast.packedGroup 6 0x1d4c3a6824f2576092c06882fe849f108c0b5824f21ba08224bac345066625d29e7c5db1ae5093e21186db0be2112c3bf836902d61d343a981f10eca05bc9e788bf049e0e548a6863f10c54f3e004800b0212032c097534787c23a167428a4306662902742c339068a292a1f0c5db085e0f820b7c16f1fb923be1ea83cb11dd26ce4db85691365397e7418df9038a3a12293c3910e4e47220b7d3cf1cbe05bc22886db1b3a1d942938319084607c41b58159268e102c17782088a4f4fc4731852691ff0dac947416f9cbe4f3c211876503e2114436d8d9d06d21d343a988ff081648ec081816f23924f460ac9084a3934f448e4416f884605bc6cb82ef072a1cdc3134e5fa71e4f3a5fac56b0ade2fd247fc6db0be2397a474c8e911fe0d144754a9186960cfc1a88a90a92326ec1e58bba9d073dc46fa81c71d05149e2938318a7e30c641b593f0a91f0d44309548d8db61a3c38c86270e7213049a186aca9171a4c8255489867e0d2c5784e5f909a397c0d245458bae1512a42c56b17b136fe0078dbea79f522421184510db63674a3985f11fba4044113939101fa52148cb83690e9a05ac9e893cf289952162af9484a9131b6c6ce8451084607c42f893bd20224c0c2318fdd1b4e521e73390f491d30ccc19c88e8920b0cec1988904a90b108c0d8936702b208229e7cd670c3a4f3c8cb54838ba233a2a40d41b22063582a3fc0f7260951f6008800902f551ee07b9306a8f3329c7f793d6a8ef02440965475889230d2a39c0f71fb930762f98443183951c613392b4a8df0d84a2b546d8ba2083a8d2c41f23494dce028937301350ebe1d7840a87b351941ec41aba8ca06aa9abc24126ad51ae068946182be08221d7c3af28c151a6a08936ea8cf00c404c5465802600440845463856a0acc04b8694a8c304f41ba5297848a022c15943758e5a0dd292ac361086a4a5a41cc10506511aa620b85c924a90fa60c786a885cb20e4641420383da0fa41728202a8bf1f8c6a2416d8ba21094068816c8d8b10dc3624e658876399291ec447247907360c081cd043551761178ecca8b738ac85c8ecea8ab1e14a2a4cab8bd632aaa2cc03921294ebe18c93af002941863379060a8af0afc20a87a4a623186c32493c8a4f7111c133843d0bc2321c93d83b8874f0d84215941926220e9a727c3c31c9d51561ab8f00a8a7076c11353858d1e4e12a28c33f085a4c6aa27c2fb0d46192435b43a9878e0ea2a26c5f10c4e364c372877ea1d71d548755351887a4d42a25c371077151262d0916ea88f099ca22c4471ff5362e2188d8aa887141c3974c019c5604747784bb798022edaa20c76706e6102aa1fc013001a0352a1ec01301a91ba612082b687bf3f0445083de8d8b177437442218d8a088298dc413263550ee1e893b31a4550e601680d4a86f186c376543588861192a19c185212150c61b783baa85f110c235c41d08d54cfe3498720a203037c6934ed988964cfa1bdc6650c4d0b961be837b1db20b92069c03501a644021f4c41507d150b6225942ca85350a44c1542d8f024892a15c32728530ffc64353d38dbe4bf2405d3d30fb91aa61b78c86863f0c7c35443e98fb21f7c412880b07d20de41725091886e1d148488c82a84f0beca0fc649283d50961378324a8470bf401b94218c86095aa0fc03104ad48f67e088a1247a0ffc1ef541d833a17ac875541b882e17240a781fea83310ac22e43df887a0f7a9cac2c72729358621a8d60a82f186c39d5395a72a1bac7fd54158fb607fa94bc1890bbe0ea494b821aa82718fc39d5411801a004404c540f806a0e52a06c037006a0e322a7c54f1de930063a28c00a817440c6535409822a376a173c41105cd4d9ea01936701ad501e34982bca80b0e4401d838ea807003c00480d698f710dc63d87d8a803178421e821aa7ff10f463d499f887a267a9e7c739279d4ff63b9803107194fee0b0921725914fe680f8460a6a311747e19350a7ef0a3c6f953f5885611629f9c6430c7e0e4a9cfc107273d4fc60ac92d6a7df431419446218c4a18843ae53ed8ce21d726c5cd8b0ee14fae16692caa7cb45249f253e98bda1dfa3b9c38d27a20952374c7450ee51b8e37186e90c4d06960d2819f00294e9e9d393e780be0c929f2c329261a09bc00a43a1886e178464683a10435399e3b38e66a7c700d401b8392a74f4e9c1954dd99bc637641428dd6a7c317c446593df8b4a130c85746a981621aa28dbd1b700a64e22974d2e927ad4f76349871ea7b71c9c34f8738a7b314142de52ef884605ac977533b8be64cea9ebc41108bd4f563f393d38faa073a28cc7310286146293ec4e3098249f290bd3d1242e0e3291ec5e1087a3f04450923ca7a30e343268390a79f108c0b58393006e08229e6c4c301ad4a76224929c9adf0da46b74d319f8234c29e5c38f0c9244b20e6c7e70faa07329e4c2b5057a015413d47e98fd204828f5c02f02e90bae8f582eaa78f1e044a652e382ca4b8a0d5c05903554ede22293b6a78b0afc17253c38cce09ea9e0c44508d31e3423450aba132002485553bf8cde1d629dec5f31fad4eee2218fbaa773369c205516da2da3c1c8fa82911bb94ede3c69224a76b45b46ee8ee305223c1a904c0c924120052331c6610cc54ece7f7845c82fb13ec2ef817c8fa71f4c0ea53ab8b924eaa9d8d0990012) (ReplayFast.packedGroup 6 0x41824b9c5f702de174c2f886db26a6112c3bf874d0ea643a44b992f72762339495d871b05fe4cb43218f52a5ef0b1c634939a92e71b6c2f8844b0efe1d4c9a9897325ed3b4e7698f11092e3c7a98ad4ab1c5d4bde248922f80b2016c9c949738f1a05bc87486db0be2112c3bf874d26a617dc2e980df0ed61e04672810501fe45bc38c914d060e124c06c85f70b861bbc4b985630b1e363c33d84ed128a468e1f094b08cf73bf477d8ef70c2a18b432a867a92e7124c1b48ed3152225cc6c793cb07e20c9c1da81e703c6023489a497397ea528c4b9842f13160d2c9f04ed39dea38bc7918f1f1a2e3b4c90394aaa2df1b6c22585f10efe1c6c16791a299cb1b6c2f8876528ca473467250e983e61b6c2f8844b0efe1d349a985f702de174c3b28227033e339628484de91673bd47178f231dce047418684e5122d05be2118ce502dd07360e688b29fbf17c426d90e9119522567888ee71e0a3c7c7938497112906aea43877e82df1b6c0d5816f0be2138c2618fdf0db617c40d5949309c54366885840a9fbf471c02b812c82df17c436d81ab084605bc8b78fde9dd70c3c1858eea9fc7113c89e94ad06553da65488485262a2552548c5f72359296652c833f2951296648e8351155524165278a59066a2372474d3fb245d22ce459890527e22a52459cae915420d1c48a42d3861e0c2c7b44217a81a4f8c86c86452939073654888e882df1b6c0d581cd02dd07ae311861b0e7107362f884e30b4a130c6a791c70912123ca4b416f82de1e342f886db035607ac377821705aa3d6c2fb84e30b4a439c8068d4f1e463bd472b8ee70286045c187804d08e222cc48988d9122a0a24143842b0bb6073210bc5f10db606ac21193df09c506ae0d5821725ee1e347f182d3090a529a7f1c21725ee4e3c2e180df03d61e343b28781296a4cbc9fd8429296d06ae10b92f703d605bc0f8876526f6158c0d5816125924a647f1909883574dec10b938f0eca52e402e816f042e4bdc0f581ab0ac64e3c21185f120aa4e0c84c9039295e0bec38c820f0132481c2d184bd0ac2525a9bdc21725ee170c06f878107c252d297bc423019e03cc076937a9fc7113c9ca8fe318d208fc97b54b9889e52de90a9148a96b05bc27688e2a95f4264181842303e21b6c3bb866f1cce4e6a97bd0d925ed2d762728b5c92e725cc2b78a7aa04b08fc9968fed0e320fe481282b6a95b0ffc29353fba7f64cbaa52d4a5149152a619c88faa93f29fc2b28a7aa7f70f8421c8435167d3d2e9fd8f4b067e0d4452153fb91b2237419c88d49e97296419d8a4491c319bc02e90552706399c95d421783d605bc3c686db0be21e0447083f70852113c3bb8f4b0846085c0b092c921ba40349f293faa68f4d1ca46ca4514b20cc452753e583d20aec944d0cf03bd085e07680f301be4a24a5193cf21ba471c10b8d4ea79f108c9bdd1c704114a262e185f7265e40348738f231dea3b9c9e7830d14b13d2e4708777089e10a406f81eb02de108c3c685f10f0217dc2e191e52592083c0d585a3201a439c2b08f4b1e4e3a649978ee7074629b27a5d4a317ea3d2c4c5949126f5085e80682171fd22c76944898d931a2c72944c33316ba15cc4cc4fe98ac612149448bf512ea262a10bc5a30ac64f842428561151605fc10b8fc1105e117c9eb8fe9131b15cc4c653e197ea3d2c9eb898aa79f294c1998a60a5131a4c15b9207097948be5d3949f14b1485e90b8a4b067e235a90bc333069623627a5c82f1f822a2c2ed821c9c8339041718f4a91c307ac36d85f10efe238421180f901e603b4a5491c71a9e08242d180cb21ea00548998ea491c31b6c2f8877f084607c40f588e10c46399c3a594a901620414a56849091c348bc2b186db0be21dfc0f590f5226623840b092c903c202ac01680d691c31b6c2f8842303d61dfc87a922f01be05bc3c6878129464f3c47085db085e08747e0882f242e42541048159229252449bd948927c9485e02e86db0be21dfc337842303d605bc005816b021208240168037242e523415e48e194a60d2c98a88e0a42f4a2490b53cfa9224f3a917c6db0be21dfc21193e1020a03fc91785f10db607ac3bf93e1020a03fca5694aea9672914527834711b952c646b834511a952be21191c70cde44cc104875d01ae00e4016855503c23c446f08e751dea3a6408f8499037222eaa56c42321ea48be1b68727238e0e549178208a7c31b6c2f8877f03d605bca5490f508461b6c2fb93e1259208242ca816b1c5e11f4a55c4d11e2152a621181f10c4a369c73354a7979e15b45e253cf87ba20bc7e093cf151552961e48a6ca92b10b420882bf27ae525423754a3935e15bc5e754a188724cbaa4fc433265e29e2a4ac82f0b32166c41250f5890a43d29f8c331066a23c29f2d31512114dee1ee841108ba50641a5842f11b50b4e12784ed1281093e2b28bce83d7108c67281eb27e217c436d844b0efe093c3a9874d08461d940f88369081652540ac93e5293e0b4c6c992bb26f61c6aa4fc1eb0be21b6c26084e2a92b17c436d844b292a1dfaa4ec63f0e354fc626193f0a9373c442678f20a933014400a41eb8db617c4225877f03e2108c3b283690816093ca4a8159016207aaa4bcbf5136552561b484230a4d093e0b5824f27e2524e2d28d4ea7e31b6c2f884e2849f1b6c2f8844b0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc07c85f70ba617c43b284db1b021d4c26f91930efe0fdc1f683f9281e15740918ed3294e4dec45e830305f62a741998b5ca6f700c4a5180152393141c8e4455d8bee1d942e986db0e361abc00b84db281e17c4079875323261dfc1f680ed01f203dc0978c2926f61572a07c5510b194dee1f683f70d6a1914a0780daa327137c337937b232515766c088bd0bee174c36d871b0d5e005c3b284df0aba188c2468739293a0dac09d83948abb170c06f8753295617dc2e986db0e361abc00b876509be12442ae81e6a95743a478293fb268d1d463a5875125754fc621082f104964362395c0430db618cc395809302464fc2a52ce2b09a23c0a9f8c485096212b44da8ed28e5717dc0b780430c661b6c38d86af002e03e42e985c30eca04bc6148dc3097a241c26f88bd0e55370e3238dc28e57121402180f9120e03dc06f86db0be21e042fb856321ce1cac3bf8429265e292297cc42125f118ce021816f0e3218cc9f854a3805e44d404f549b86d60e52a46c45d082628ea9f8c6db01e617dc2e98665113a1a6c321863f291a03b407985f10eca048c1ae93f109be1dfc28283f707da00540178394a91b03b4097948ba7c6249406d5347a94a29da97bcee31bba3c2c781801f0d31484677c84cf1de53fa69fd93469d0b3a14a464bf588961d34a254633808603e4079868704ee1a34249871901da17dc0b785d30be21b6c085878d06ee136c8868485095e12cc097948b0c66526c1278bf508420bf41fc840525ed2fd606d8fe9006a07a2319cef91dea3b847798ddb1d9a2fd4319802b009201c41419210a9171a3434386db0eca16dc01b801509be473c28382ef27351cae3bb872b21ea14240c79392a7cb4cbc9a352f7859641843bf4d81a7ca43124f9c421265a08fc36c93b091b3104c20889f2918742dc46c88c311ae10b4a3c48959b0222527b4d19b0eee15540d54e2383c226926c0c111022a36e252cc0570062027244ace23023636ea10bce571dce013444a40438db617c402184e3098205bc10b8a59227a3d6c19492fd04d203648278f691b021c6c35f86471cc615547694d81a916225c98a4a59842e36040b7804314b2528c97b54a9a0d2403415b54a38db61c6c8349493a01a0ad297bc6db01b2413c7b482b5201a4bdc9f2d353113d4bde2498485057a12c40018f231c5e3c7c68b8ef494b3085c6c0816f0db6010c2fb85f109c6130438c948b0cca1a4c3478a5925ee1084996894b211e0bf401a93e4a5ef03648278f692629296636d85f10b1a4d4c2478555201a1dfc15983f707da44641c642179b021e340b786db008617c427184c325ee241c7a58217279622f447c904f2872502452c8ac8a797108438c866527961a6a10bc6db0f1a05bc02185f11b024bdc7a58421120e138c26184c1090e524c45e88f9209e085c06a5409a812394aa49c4210e321a3484782ff05fa00d41ff93e587f2189c1ca87270efd4bde36d844f227a0ca49f7826f06561d4c8a5914d22dd3d2e06c904f120e07349d2938b221a22f44754d8182de1b6c02185f70be2138c26085b3240e360411f824701b21afc827871b1ed2199434982ad19724c5431385950b1a4f941b6855507161cba6c0c6db0be2010c27184c11b0244f419493ef04de1d4c6c9864922dd36062f886db0086481c3c6816f0bee3f7427184c30b66170c9d2824d049603548278f6929263b4c8738d810b1a123c93e8557002a0db497b4d818db61e340b785f1274a093427184c304960354a49871b05e241a42d987810912360400a83f7085205540a0817f06063d2c176c5db05da086aa49c7190cca1a6c25793e19e4238bc26a8f10a74b03644b9539594a602fc06188c2a3371d941b4919a934b028444890e91e3e3a647738de11e0a12941cd81bf13490e1e0278386a42f05940aa8318a1d325fc2b98acea063156411349b597ea26dc2b289b4920b485c4824fdf823a047c6dc4ce580ba19bc313874b09211d4e36d85f126a6112c24887530efd30861ff83f1072925ce0e683028e8f40c46ed43039de61344714424f849e2f62021c16f0bee174c4b990e927c2108418186db0be21d9402e8747091a3084826900d2706010c28192ba984312343b293f126f61d2c95d8c208e8f01742f887650922227c3378043209a5194a4e430389264f84210878d02de43a42fb89730ba6170c06f86db0eca1dac3c086ef00ba121482a8d8107f6113c3bb8fdf09be40e4806938307b2339418187190e524e949ca856327f63d2c77f8ee11dfa3bdc74983a30e8d4e5676991cd89da2a426c0c48508421b6c2f881ab002e47343578d8127294f863c6816f21d217dc4b985d30db617c43b280d927c241343bf83fb2926519406c85f70ba6136c02e900d09be52742a888b309da3da2a4ec4910c461422a49c6db0be2413436d805d090a0424672800b0c3e189424186bf0e361a4c2579181039a4c547148ddb02362a429f0c16f01b217dc2e9876527c24fc2a43c4ed12cd4fc602e866f00324dec24853e182de17dc4b985d30db61d9424286211cc61afc38d86930d0e42243ae872b00854f7e0aa81652291010e02184dea1d317dc0b785d30db61d940f98d9d26f643a29e5c63f211e0bfc17e8035268543a60f985f112e61b6c6ce85f702de174c874537b8ab6137a97bc155028143a63108e6309b6) (ReplayFast.packedGroup 6 0x1a6c0b8838b0712122484789731e9508ae167822b0cf6204c45cd1672279204e63184b1246519ee36d82cf0f1a05bc11580430eca1e044098307089e44f4082874319ca1c6c3578017118e19c413c920f26a6036436d871b0d5e005c2b180df0be21d943b586ef09b6360429284930b1219ec7ef85c3234652cc2ed83e10bfe22e44a088670306214c2a548c78d5e005c07f81051ff60c9c353944101b2231c45e8ac099cb041444b913c97d71cd48434ac19fbe23ea409c6db15821c6c3578017134a08ac63182cf0f1a010c2f8876509b6017428f8525119604240588813118e3fac0e648138e361abc00b88131ed226ce3bf83f70721269602d948a91c326cc2b5857317d50b3e02188e1020a2694331913d0db61d9416786af0e32005c6728671204609e490781e321664d4c050946701324e2423c9315169a262c600897f068e3bdc14d8ecc99cb113c89e8ffb064e0ffc1f886a719ca43ec35f466382d205c404c42cf8db6113c07f8105227a17c438d82cf0cc6389c13c916f226a364a713c44f0be21b6c38d866301fe04147fd832719720ffc1f88e270d36528c87dc73707293f8e29b838b0a69388e29d8d5b82ba00524d2c04304562384082897301fe44f422786db0e361abc00b89a5063a19c481190fb06d217c43b284db1b0212f423c90ad251e00524d2c04311c204144b986db0e36113c7fd83270d4e11dc89e8ce50ea644cc4d281691c4511de25e84770d7d33963248d5b19c925ce22785f10e32198c4b9827926a645bc44e4ed38b4a16cc39b86410a6925ce2f886db089e198c1678ffb12e61b6c22783270be2198c713869b0e6e452a713c6db089e0c9c1f883ff1ff60b3c2f886630d1a189c39a912c92e7190c8e78cbf0c4e05c439a853a91c308ac63186db0f1a05bc02193b111c2014491980990212121c0b484ad016214ec39b8735273625ca470c6db0be223843bf844b201a0fec1fc83ed07ee08ac0b793b115821e3402187651c4e231c17d81cc9c4f1c6c631864904aa3f6406f916d1166136c71348b3a1d222ca713c4bd090e42b49cd8735072123869bc86db15821c6c35780170eee08ac0b793b10f1a389c46381cd08422382463cecd1dee3b8477d8e29118e376a713c6db0e361abc00b8c630c92204c470825498c7002c004810895831c64115816f0f1a2b025a6ce2711812b069d8805d18c610849c1493da6a648bc0d693928a4b149492d422b88a217c47e4822b1da5245e560891706a20cec5a64917927a0ce448b4ac191e62a8c19f8ac09da71b6c34348c78092231a343c5f11b3a1144899822684571b6c2f8845100861e343438103020e12142568ed324d202341154ed3844e519c04c91b728d205c41b4838d084225ca343c687008611447698589097a11e49934ed3890a1a1c22885f102de010c11381030db6367476990f51cc606c41b68735001a0574791c3930722108412a4ed38db6040c083948b0f1a1b6c38d9069039a03646ed8ef71dc23bec7148049118e13447668cbf1de51a1e021878d0e321a3434384510be2089c08181070db63674242910d095e3b4c87a87350a7605a40ae81b09da711440f9876506d21d3472e81cd242139762108e5c98c7073452dcef909a638a2515cef51bc23c447738f2327f612641868a5a8b2b0a046ee8ecf052a3bc22adc74b0ac106ae2e285c11455010e2f886db008605bc2fb855b09c6130c0d58c631da63f8c2ca812d025601f4043875301b64ac411f900d26860ad272bcef51dce3c7c72b8d371e214d0e11f84210e321a3c8c0894b1a3e4e1c80487e29fc71b6c2f884e309860244094855d00c61cac2e9844f25d60fc47f1518f87da1dfa887cb15194e287a769c6db008606ac2f8855b09c6130c0b78ed300ae503c38d918f221e10840958c2926860fdca51838ca81f015c332869b226b190c31f94a30725443e04280db02553b4e2ad812d0085352e2728a248357010c2ad81ab10db025409641ab808606ac049855b0259085e5548b55068a2bc20d5c5f70db6010c2ad90e7090a12242f8816f0dde04b425984ad03564134a4589b5042d06ae36d85f109c616ec2618485025a12cc38d80890eee04ac06d842120d20bcc0d5472b806a44d22e9c7532019157694b92a501b5156e6a585f702de174c2f886db0eca156c3bf83fb281e05bc02180ed0db617c42ad877f10da157404880872932352c23e812307f603cc2fb85d30eca137c39585050e32525c769486d8db617c42ad877f0896352c021855d02de1d942fb83fb01da03cc07c85d309be40343958719056e091411f94b08e570fe438d910f0d121a3c44e85030c4d156e6a580430aba03cc2fb816f0ba6156c35780170e55156e36d871b0d1e1a242fb85d30db61c6c07985f109b622742ad874b10da189a6a5c0430aba03b40b785f7012a1a4ca5690e7057a352c12294b181b604baa57c7db194d52b634984bd240e0af2a45c5f1201a39b4225877ea81f136ca0753438d5e005c3b28421268604bc06682f321b14d0e0429342a88319249f886bea327059400a472b8eca1d4c8c946338c7e190c9f9948b294604ba177c03701b6005421082ef28811576021816f0f1a1e04319872b0ab952763248626953b2a741998aa8a6871d943bf90d9229a528c9a1537b917a2b822aec6db0e3640dc357801701da)) (q (ReplayFast.packedGroup 6 0x44f21b6c1030bee0a0437385930db6010c10b831902d2077c02c836d084208fc81c82c705f50db60218217020617dc14086e70b261e340b786db063205a40ef80590ac6037c3c0836d0ea615f2373c5f70db605bc021821702060a0418c881301b24ec44f986b5058e1b9c89e874b2735204e9a985f70db61e340b78043042e040c14083190ac6037c3c088130afa08fc99690390e324122409c555227915f62e193fb102623a218cc5f108a2367418e857f24d20c6444f9296863b40c42c942818206085c021816f0f1a1e0418e84b10db61a4c38d86af002e1d94140823f0d661ad415b805b2072113c633910685031abc00b85f10afa16242b180df0eca036414088b322f20aea459c4db0952147c02088ff22910a0606c85c3050229e4409c90511b238a46ed811b11850c7636d82170d26040c2f884511b3a041c113914f09620aea081c10306390db6899913c863b13b42728950808305c412280408207085c021810302d23eaa081c16f0086085c36d86930e36040c1b6831d011e41cc353431d847e12f415b8479063a1a9e8458fec86db1b6c0b78043042e1a4c38d878d02060364290836d011e1a9c8a4836b0a0205740a0844f0eca12142569179035e14ec1938bf50e6e457a353c485095a4c545a68303291252144d8436d8db6010c10b86930e36040c35780170be21d9423b84bd0c4a130435390ad090a0db4227913d064e099c87a436d80ba51940d682cfa16626ea081c5f108a2367408380fd0206089c8a782cf047e0ad2167d14f0576023c0d391970c42398c35f422ba81a036a10bc6db0be208ac10b84e3098616942d980430bee0b3c31988130e3604b4095805722ce30a4895836d0efd204e332910d21b614f40b4817102ba164c24780148c6712c409642cf8db617c4115821709c616942d980430c66360416788130e364c4c4598169226222f48748e5691670b4c29b91650251204e3328ed30d3518ce021822b042e1b6c2f884e3098216942d98487090a18cc38d9313025a12b43fcc5350d971cd43134633a30204b2140c5db265e0f8421c85ff16a2264c6988866842f08ac36d86330502085c2b180f901e603dc06f878d0f02170c3a993fb268e3c1c78591f51de20c341458a428d1b17c43b284db0922149433789b28cf70da422583b68c670a0410b85630db608ac07c89a501da03cc07b80df008605bc3c687810e32170c346863302461efc89587f90cf6027c0188d548d1b158c36d80f9134a03b407980f701be042c37785c3025e18cc34682d50d951fe62bf889c8eef0ffc0a090848d974fec9a38ddd1e1647d477882890ff11a362e1856301b600e433dcfe9242118ce1b4844b077218cc7a94281842e12c41404663802a0f961b5918c85df1afc00a873702ba14f2140c16f045603dc3c682170ac61b6c07c89a501be1e0409782810e3630a445e82ef0b8a2782177c6af016a0bbc83493fb14910bbe17783e50cc60f8421c8aa08cc73a145208a45292a290a177d32f27ca290452292e914850a06257821784560a0436d80f9134a1c6c10b8c2926f5085e11586db05021c6c10b80f30ea603e44d280f701be010c3c687810b86198c21082ef0cf60bec0b483ff07190bbe11587810db61e340218217050203cc3a9871b01da198c07c89a5206a0bbc246931515c22d743468ef71dc20a3c778468d86722f6c2b48bc68cc703e44d280ed01e603dc06f85c30a42124427e812f0cc619ec0428015294614ba33dc8bd2955198e324922c8a5f0dac8e845218c364d2a140c217045603b407980430cca443434d87370a7605c46ad42178db608ac07c89a501da03cc021878d090e0a040918089096612b438d8521042e1cdc711452188420bbc17d83ff210a05741c642ef8d9614ba10bc255060622f410b8ac88503136c11580ed01e617c4021816f0eca0a0425e84790a421abc00b90ad05de04bc61480db08420bcc1ca83f721b114be35780170eca4fc495d83f70eee421a290c6db0e350bbe297852109bd0a060218fd90db608ac08580f9134a1c64886878d02de010c908812f0d1a121c24280ed01e603dc33181af0502033417783f707f21ddc5f5939a85df1b6c2f8877f21ea1cd498e82ef12490a0606d8171006e42cc4c592f712ea0a044bd46638db617c43b2836908961dfc3a686630842397420285b705f9198e22580db001a24f210bca9d0672085a29cc42f08bd0b3e81a8fe2845708ac02186db0be2138c2d985a5059e015c33182d322ce12c43bf8a5906db0fdc1f6838c85a7488c29c42cf84561e340b782cf05a60db436d8d81065219ec2dd93b511f116ee08b940886db05bc3c6822b059e0b4c02184870952122436d85f109c6130c26085bb0eca1c6c1b6890704f2113c89e832b06d2364ca2083f10e6e0e3a1b6c6db0e3617c427184c306524e9421093b511f2413c06a92bb06da5032169c6db0f1a1994257869b1b02190c19493cb1e950b3e115816f00860b3c36d85f109c613042d285b30e364c4c35f8f5b120e0b4c40993b5116643a48b28e56902710840b481e10a6e44cc9918c948cf7394c272891685a7241c38d84c3090e12f4242847901aa413c33d8813169a4ed477a82d311d5204e2d285b302d214e4365c735257519ee36588f8859f1b6c2f884e30b4a16cc3c687190cca443476985370a6a) (ReplayFast.packedGroup 6 0x1a043178d5d19761bdc3358d689c4721d4158827d241a33ea65dc7690ece193c31349918616138464b448b9a8e0e7420383fd0cd60c9c6d4830d1682122c04b84b1168a26446cc85430392335c3a08cba9c27351c6bb8769080e16e43b384090b5e0ff42d384030c9e12b483086271b5a0ee4335839d064e36a41868b409117222c8aa8db09c130b7c11d4def85be38f26e6c05500620aac04e4dbb8c96306a6cbc7872571258e35889628f530e043d448f7921623dc1a289429017052440593aa9b0b17a422182269b03014c01791148e671fbc36846178c2e1cca6b7cd6f1c2e07246e64d6f8396071474449d9803a27626adc049051201ca6aac2b11851352e8de8fae9a6f0fb41f79133113e0eda4a7c4ed09ca253a698d47d25a9339614f82991e9d33863588a9e9947060421a82ec993f173c1084c1b8b9a15ec7e34bfd9a46440c6264beb86c250ca5e3c34d27ad2d7620e92b688b70f0c22d4b4d80b64caa58ec5d11b092b061458d36953b055c85343db804e0f6a522c417261d290e07f93ea880b0dcca2143f3880a005c35783f30601084e0f78212948300ac8f94a2b80b246a24fcc65522d527ce20c8ca293d7018496845d38846174a49ec413127926ce3b386269363138438d49ab81ee04b24d4c63f26d11d462ec87510bfd22ce2ab88b292a7254c06d4993886210b42158b4a931b382424b8e1292eb13945f84973871e14cc1c64953802605d24a4c41904012506007800901b524f69d982008a5f05542974925924a3d941448dfe924b0a7c6f749179bee3d7c1468f6e922317642ed85d715052416325848291ff0384a5048e9885e3132470c5bb11f1231e070921e918716bc2dc84e291730da40da48b380c21242409c6730c4d1fe62ed87d91f82045c10e46ad9a8a12422ddd4090b76047c6dd42d185a21ab23b9c61b09211d4e20c81fe8ea34a44433474b87ee0fb41c747478026003406b46e7827605d2365c42105fa479c180436b801a0dac0ae87728d1b108c6cb46899c66133c716466383e635ba2fcc419193d174e8e384608b27104c100457d8c921afa2aec4e512a5156e9f190948a5f141429745258a4a27ac19f89e48a4b0d2c19a89f888f3023c4b34477833a4e4a1fdd0370e350f9632290f30d7d0e5e31f8643071d0db63208480863b1d145ec4319863226a42b58bc8863315bc2b289aa85a7244449083331291085e20c8345194505be605856517f9040e2ec8c1a811f3f7c3a340438c3e4daa020c5f10db605bc02182170206010427185b30b4a130c096807d012a021c3a9812b01b64ac411f900d056a1c642be83fb1139010610b8041011e020404580430be21b6c08184e302d216cc2d284c305a6076c331408f8be21b6c0218217020601040b7808f0bee015c04d81710066138c2d985a505a614f42c987370e6a49f2047c097011e138c26184ad0962121406a904f169a4c52177c17f05d9010610b8043008205a40ef8fd90aae16248678281913e0aea020c16f0086085c08182810db617c427184c10b4a16cc02084211eb608fc177908f0e3252a2177c23f0be200240b887530ba6409415b80390d121a3c365853c80831b6c2f8810309c6130c26085a50b66085c02180410e361afc39b82470c8e0e5c15b806305dd01062fb86db02de010c08185f109c616cc06c82170502130c18c90cf0b260f942aa848f0efe0fdc1f6801502e209149a080408633085c34786890db6010c08185f109c616cc2d28fdd09820c648f787f8863317c40048753113a189c866855a85031b6c24486930be2138c26184c10b4a16cc38d82811eb60c62140c0d908ee0a0425482ee850311e402041038db6040c07680f3042e010c0b785f705020c74292809106d914960b78043042e040c140831d01e603e4292857f0ba6227415d45258bee05bc021821702060a0418e86db01da03cc1b6c36d0b250fee11f842109fa0bf462990850efe15641f2436d89fa17c43b284db0aae15541f2877f07ee0fb41fd851f0a4a48041ca431d8db603b407c80950d261c6c09786af002e17c43b284db0a4a0e5c06d8319847e52a2140c5f10db6040c07680f301f203dc06f8217008605bc140831d0122048c0438319084208fc99682fb22f60fe498a877f0ea2238218cc78d02de040c07b821701be03e407980ed063a0244043812300860a0436d836d0e3614848bd8491262a0c0c00a84fd07ca05fc2e185f91a962c7453b82190fca1f6c18c80c313190db608180f901e605bc021821701ee03b4140875301be0c7404880870db617c4158889d09fa0db41f2949886db44cc8c79386863b05bc021821705020db418e812f019a15722bec23f08421c6434782fd08fe42140ae85368abb08fc21085f10db6174c15d8719113a0bf462984fd210a1dfc2af83e486db05a42e992970576005444e85010a5d0c763c6816f0086085c1408781025e02d406d80390b861b6c3a985d31456170c2fc8d4b06321f647e08a8b1ae62f8a18cc20108322632140c6db012a1a4c25e871b08f252c411f9069201a4c7a081c2810206085c021816f0db617c42fb831900a2446418e836d0afe022c845801900a217c486f918f0d190db645c9372863b11446ce945306390c661408103042e010c0b786db0bee0c64373859302d2077c1b680ab01aa4ec42ae92e319c2))) (q (q (ReplayFast.packedGroup 6 0x1bd2000c9130002121c65d4913a06a0002204c2910cb2047c3878b408003244c4d989f908122a8c67f80010ed21d9c61486490c4e19ac2688c7095471da43b38d891b1a19242bec66b0c4d102620480010dee2a8c6c48c290c9215f463288131aba0b5469f828b023a0c348364aa389a2000467f8c2918a927e64d980011b4a361c61484d118d526ce2678cf49147014c61f488ba1e23ff482b457d8ed215f23d4cce7051e33c23afc457158d19c6a08817883a31f540e8464d861a2a8a204c409187233d22acd2a9254d102624b89b283b34314994889e8003000445182ad03b219cc65d8409092e12646204409987612946c34249808e06fc4204247a39601da0ecc8a303b2193440941d99926228c156800104fa10243388673102632ec3148249048e07642ac87030cfe21ec3de84cf1ae2357466a811f15d515662678d8683b3204c31480630ce609f40ec875f0ab21ea46bb8d711afe32cc3818f408f531ea408f870b1116133c3de921d1b0d1ea66ae8d6d1ad61ea4657488b80ee133c0e28cb68f531c8c3d4475f897a1abc1fa85af07fa169c23286070ebe1c8467d870317dd07661fa83fd0b4e16d409b801503b214d425e817909220674232899119e107662d783fd0aae076485080fd1f9119c645186710c9e204a338c6710812324c13e8c970c9209241238d791b1235946d8888b023e21dc43d90070f7a2f146798aeb00ee142c65e89f919b1325e45188138ed21d9c409467191460ab43b487671b4a19cca4e44099926228c15687690ece194c65d8c97081252746d2440984fa228c1568c930ca632ec64b8c990ce21da43b386570812047ca4e8d791e6a36c4341887710f6401c3de8cf915d6366c2ac8cd888131da42dc84090b5e169c64d4c998ed216e420485af0b4e32643878657193735b46b2864920c1326645182ad0ece358c6d286ff0c924d546d44c97992e1c2c3818d62992f09f426786719ae2361c6ae8657023e3654341887b0f7a2bac66a855f0ce1324e45180010ed21d9c3398cbb0c4e30ec32484cf188515662ac8c88991f0e2c41546718ece1d9433883b50ec132263b387650ce21d5a642c8770d0531f62508c3c978b18bc24f9108968319fc89f8d5a8deb1bd423849f9836e4272451c8a31367244c67d4991a5ca2f12489c64306f71da43b3837a9147000433a82ba910744e48844841893e480a315c62b26891ce63b489b28a5b0fd41fe876504bf11943ca40018ece0ff43b284030556097c1db93bf000101e6296873880030aac12f8001092616bc2da805700f215848c3840707fa0c9c2d785b50ac2100c1db8cf719da33c46868cc919ce340c1ce8543061a2d1233ec4a119ed01e612f807900020aac13e8ced19e234346648ce7092e1c3c32b915319ea3f4487288751a0a18b433e448b87962f8212fc00109260aac1fe840300a644cc1dc825f0aae22648c388c284bf000403c825f04cb128424b8d8284bf0aac0008493226601e413e8cbb0ca619ac12f8d431abe35d46d18d9f073a1be418682610ffa3f44441887513f1097e00084a100f30ac467d400185560ac413e83fd0806388c7e880011aee351c6b1826519ae01e48b384b11b5a0ee424588b280f30004158827d1c463f446bb82ab1a8e358c1328cd70ece1d944208c9706160134689825f00f2194c1cc8c851b59210615882ab0002358c709827d1c463f446bb8d470ed2101c2dc84090b5e0ff42d384e1064e36a432e830d04c221041ce90611b5921066d48d871b32358c2d385b50c9219346d28dab0a6a143c37a871b16c10996027839b21ee097c4c88da88003388c7e882ab04fa322400088a30cb2334c132804f222643dc5a0426599a231f41328cdf0ed216e420485af0b4e19bc8308cbb0c9233542678cd884cb0e74130830d09c23372000c27d0556388c644920d10ee401c00086530cb22102000c27d0556388c6448fd10ece1d9400088a319a609941cc89130cde32162af8760922709f47118fd121ee244c5a0cc8b09c235f2489c27d1c463f4487b8079194213846db48a38556339a420c40307fa0aac42083b900621da43b385a70b6a32ec3138d3f0c9a091c6a88cf3195a1d040eb81370aae228a420c7690b7210242d785a70cde418465d8b40800309f41558e231912483443b90071fa21da42dc8767081216bc2d387650002210433791670abe418465d87610c9a0e644898d431a7e43c46a8491399a6098418689131926323c8788c9c922713846814841855621044898ce69757181c3af491399e20e74686484188060ff415583b904fa388c6448fd10ed2101c3b38841064a244c5d58cd3061a326c3358cbb0c4e323c32484cf19312eae3b48767190a0c3c6a6866b1976189c5a0cd3f0c92133c6a4491384fa09845a08c85012a045c4894841855609f47118fd11082098467348418556339c13e82ab1c463224186840307fa0ee444c8bab095a121427087411b3e36344208cc097570aac20183fd07722eaa644cfd107fa100c69d8d590cb2454c6678e2710ee401c71e83b91ada0e7403c804d1912394c44cc4b10aae076c44c4e539abe394c6ae84ad1755394e0008031108240b48788caf0a1635ac1c581d7213938f63b485b9081216bc2d3866f20c232ec3248d5d099e3592711c2ab056209f443a8e231ac634ec713c6590d06) (ReplayFast.packedGroup 6 0x43b403c829b0a1e204c31482651a220fd41fe87650cfa192c0158575047a40cc43b825f0d0515d603c829b04ca143c40986750cfa192c44f8d1100020ddc2ba86511ad61bd43418bef10ee1c548198db3118648d432a91b518e91bd61fa83fd0eca097e377825e8aeb00ac14d85410c521d94360850b08ea20fc803885b10ee15d434185f70dde1e4a325c001080e0fd46c88d5d0c8a192c16f82fd163519f600083f508061cc41bf838f1711099603c826500f2143c33e87310002100c1fa838f094234941cb88130c8e366c6af8c4705be2bf2325c64b0c8a362233ec4a11b42099432588128a1f01e42878c7d00f219d4000850f057219363d48ace8a1f01e433e83fd000201e433a82b50f52100c2878d81076e2aec6648ce7073633c2287c00107ea100c1c68ab10a1e0e0229bc3c3283114d6232905d0f31143e3b385a70b6a1cec360864b0a6d0e5e6ba837f1b410e0e6548cf0843f2bfc3588b9480f333ec68880010ed2101c3b383f500f20e0ca0983970a5a1c6417e93850a6a143c10f864d070243f437a8acf093235c41bf8d908c9b000420383f505fa2ac454984990c9a0b7c8868d208c9b44346c445358002356468c8b5918660a645588499221a357210fc50f000230dc6158c6d043e3122287c0010a1e30dc1498c2a8a1f000414a829f1a390e5e68883f507fa1d941bd83970d1e097a1cbc5b50ece0e0ca0985a706f6190429a863d0c361a7438b83971abe35ac5ac8d5d1866143c2518b84872f16e4326890700c61ab407c89770dea079c1cb46f580021bd24bbc64d113e4314000819d0dea0e5e000840707ea0bf41cb898112ee312424c8d90930335d46b8849d186d25de149837f152625dc476806918d90e5e000840707ea0bf41cb8ce51b3635e46c488591b610e5e16f8b1a87070fd4201839706f501e667d8d1100020fd41fe840308ca26041c78079070526066888cfb1302433c5d549819a220ff41fa84650706344465983fd07ea11942d782270002101c1fa8d111c921c6417e8b830e2e1d943cb85b907fa100c332805722ce46041dd85830d5a4374171898115ea2c0457b8a4d07964d42659c3fd07ea11943b3837728262eac72480570702077401787690ece4e1404f4ca986fe341262ec02f00a604dc0d8917702f12eae1fe83f508ca0e0a5acc0011ab234641bf8d6a870716bc2d38baa870300041c18d1d1a660e04654438399860dfc1c18cb285c700045ac8d1918ba0b8c6b24d2f8a66192c1c6873a93b301244ec4d2b80020a5c1518c2a9a2b515c4184c7d894a31f2636c00118560b7c6214c59894a2fc25acc00118b22d646954c5985be0b746364c478002101c1fa82fb22ca351a61ec00119c530ee01a8fca985f125c5f84b5985c2316237acd2b099e3482326c40707fa0c9c00083f505fa1bd461d864d092a126461e464d988e2d6416f8c2f0c9a35225acc5b50b4e14d40008d151b320c345ac4c478b6a169c29a8a97162e30bc6cc4c3b8002101c1fa82fd1a5e35a46238d9f1b5e128c54b46f5800234fc6c48c3b1a42363416f86f4985f09fc14a8c2e9b5f000469782df1b5d043e087879e80f300043b383f5080618fc03c94129da70e745bb4e898c361d5a3fcc42f0826171410087db0ff24982742c14903f939f618082fd0156406a739c447058e0da47f2921503ee0fcca068015245e5092729c3ff07e20e323cfc29705ba1e7a724c7650f290ba611782e897ab032c8ae4ab39d2a37740dc8e7093b725fc55b83d1158d26b64ed8ab286330c644d645b78b6e00625e5c00d219526b65e58bd50ace26b271ec34b27ad38ee07a844d2025389e20783d108b9388e2e792e09927104c6494e138b4e16bc3054d699ad20a54623477d88961df26fdc0df1bf5382621f88209c07176469a4dfb9dd64e2a6dbc0cf05f533966728f4f1eaa0a7c6f64ce599ca380c14a8f7499cb33941498dfa9b5b10f46264dab81f20ca26d4c41f256d368e049812e9b3300046928d210a1e34ca6a3c4071a8d365e00082fa9b2b13ec0a48597102d01e603c838c9b0f106c7a8446b883a49942354d7f868e08bc71d4c9b81ea326a6bbc4d1099e38ca6b6c42f178d356e05a81289aa310b422f4d4d883a498a6a3c00105f9350e049812c9a771e4c92f4d138002101c1fa82fc9a07107c2324cff81ea3f7267cc8e91f864c92405c413101505f60c4817c99af109466b494f89d6253a3e9d3ab02921f4a668c44f19a111b6236845c99ef01049124cf3a95e21a266fc43917f9337600091c299af033c7f84cd5987239d2668c6dd0655333e04981e89297252c68f4cc19fde07fa65ec17f1f5932ee2ec8d9691130fe423247c591121f140734cb79e06115c7794caf8c6a3822315c6550c5532b620e912299430b747244c9d8bda16f264dc44d1f9132661b48421255d325e3ee88510a2d11a62288468992710c422e492589a63c5248bc925122d31c601690e28caf195c24d91a693b7052c0a389da95672acc4e9814912ed31ae0228115094a01ca62ac04718a93196318867e98ab00740df829900e930fe20f925e987330e4739850f1cf930e628985111e3127e631a89f896c317343034b4196823bdc14d8ef096830a5c1498f0695d71a8ca1b86b6954700ac23a49f985be0a4c11d49b3861a2d82489c4ad20691bd6024811f0512)) (q (ReplayFast.packedGroup 6 0x9fc79c86ad0dfe130423882d505be3cd431e86be84c7098c78d849908123cbc1318f1b009209fc08f89d915f23ce426782d522363cd2204c2631e3618ec00e849f0811098e024827f04c63cbc32c863121ee334c79c869989c2396a318c01d0ff63f44819863126b632bc2498e3722ca3cd2131c01d009209fc2558699110e396c18583110f6e1ed48198fd1195e098c79a861122ca477c71b488789c2276479c469989561904332804904fe1a6472d84e11e72047c25190f71e4e1ffc44388b30f7a39fc6968ea08d331a642518f268d33044c25586410cca007413f8887116639fc7508d2d03721edc34c90331e72411465787131e6918c600e86310f6a1fb443a807304760d3c33f439b84fe096c02b809b1e1a35a475083bd073624c46b58f3909c2045c72d4d6b84fe27646f480570dfe19740858117023a396c71b802d05b23c6c8da8f2f0966026c7868d691d42444c3fd9033148135a686781d71e4e1eb473f42d980ae08b412d87bf095a0b624ecc11f13b135961038e5b01563424686805b002a04ec26f49d993b241ec314439784fa0aac17b8eff1dda43741cb8e5a910716e473f4811899e3c6a2bac225044616842ba4131803e220a002c01f0262001440887b700e9357e00680090361357601891e29ab307d495483f29a8f0b1c4c18ae08867104c23743a78bda351a102c40f074d034e10280d284bb10cc12e42b98aca0ae2178c00105e1352e2e48e84848f00041234d4983e64d62124c2a504912fae1e38bea9a8f06748754d39800234e269fc001238934f63c18e028c53012431448a3805e228a420c5ef10811b7622786dc9a53000469442038832080a699c0d124110e9e1e183a69a5f36fc9b3425d86720972692c44b2899348631e931090870a6442149a98c7a26a268ec3710e5d34662178e3c88db11b42ff4d1787da30d2688c44f081534162e7927699eb10946db4ce7888e51c2671c99f061e4b32613c44f184d333678b84cf1e6533266fd938b1cb20c347284cc38b9624f2659c58b0c1932a62178e4f1ac132461a08fcf259d0446209842f0bb6117c08891909917104c6a54c818b02417263ec51b20f107fe20985cb03fd31d62b48c5698db160c8634c618f162532628c5e725b9312607b8fa6988f16043064c3d85ba34f2328c33308b119362ec87708adf15bc17143a3987a0e8c3268eb087470e8c3288f5c987b3de43288eba8fc31f8492b4c3b82fe42421d4c74507511b862ef81830dc124063d28900986f105ca1d43d786fa41640e483d698570d2c7144c278dd60c9a60dc1c31bc12eae29184de87530d841d44b95878649525c4c0c901a20052120c08b04820aca36ec6dd0efd258e133903e921f258c4874b8586564d541924b59a28e0caa06ac00f001203524cac99504352606007800913012bd60b48c1a959f10b41999478918f10bc19f91af118d2b36226913a9577060c2b582ec956303dc7ed4aa3889a03d411146e5889a1b924c0c5e922e603bc11249778c7e40223ebc41f0b9e48dc3eb846091873f249c88c9090e7175c17148418a0a06842b0483f8ad6315a41ec5c518e5204e9b7800d116d1f5e6c285b919991f1620980bb24d625223d4c7871c4d19f63c3867c8f330b1c06480ff25951de62f3878f088a1dea3b4c7c50d991cc62098cc1192507560ea87d708b91bd62f687788dcb17a489d8fcb044d1b8621793d5043519f6218810285eb1b94370862685e30bc417a840a8ca30e7c1cd8f608c9b3aec1ce8eac8c97023404180148c530a2487b46178c5e0124148921b108116e60558c3a8b5f12748fd457d9f9215d61f6820e880f0b1c6288ffa872f013487b4311808a0c421c7c63b072e20f455143838d4615f21c0ce5b022a37a2171c5c10bfd0ae627d85d70a8d099601984ad08fd097e316861722a9091e01d91c4842b1c3c08f824683b3085490c407984ca076412f807900020fd41fe840319ce338c67884a5092e309c67a90e522ce0e3c1c183b91da63432132c1d904be01e433a800105c6099415c800119ce338c6788c810c62013443991671a190b8e03c81d90f5219d400082e305722b3a171c07903b21ea412f86750002101c3b383f50806014415a912b071a2ac41c0873b0c8a0bf454b90dd05c5099603c864d03b3344403c825f04ca0762296c03308f90766339889f00c6100c1fe88b303b215541dd900d0cea14b400083f5071e101c15e832b01f244641c08b8909d224a2296c8130c8a099438d852c84cb100c44f855507fa19cc45983bb201a1b7c296425f84be00043b383f5080634bc132450f9cda0eec139426584ca000420183f5071e2e241c18ce2872f0074023807484bf099428780790002097c6928d751b060a6c409839710ee48346af4397800234940158d75053618c4819823d072e19142678d9a8a6b04dc0eb802f1021097e12f8c3c81cf045c073425f8a1e099403c8d110ed21d9412f8d711ab20a5c2ba85350b5e1bbc37c93a11af916be6ac8d710b7218a46be85af1a2e3182314cd710e2a133c6bc45af852e16ba2dcc2970ed21d949d08b5b1afa0c3c32a8d17191646d463045359ab20a5c1fa83fd0b4e1d9438784d118c216bc36f85348b5f35f44618655236915d66ac8675000216e42d78c37057a241c387811f159a4b04479425f84ca01e433a80010536) (q (ReplayFast.packedGroup 6 0x115c0028eff055a3b7413e801b1e3648d471b805b1cfe0abc6f48215048e0c3c1ad410d80b639fc00d8f1b000a0abc6f4801f1e1a3bfc1568edd04fa0c4462a8e5b04be3a8202dc01b1e3600141578de91e1a0ab476e82150932210a002c115021a37a400d8f1b000a39fc6848499042a3c344218edd1dfe0a7c11d805b169a34fc0988037025e22bc25781e88477043410a8f0d1bd23bfc14f80051cfe006c78d849910863b7408a8d09025a22bc0ef8d39006e095a10acde9023e3bfa08ac10d1bd200141be8e7e821b043471b81138036134478d410d805a043409191b8821b00b402a932b0cce4d942238005021a12cc7a488ac821b00b4333936500aa48aa002c0050a8204348c08de8821b006c78d81131dba133c2688f35021a38da089c00502263a84786801b1e3618ec24c801f1a0e342c0df8299042a31541c784d11e7a1edc3dc850b09f638dc8198827099e08ec79a84cd098e0b54432911b1e7e3ce437d8247022a13dc2fd85fd10aa1512123c01b1e36007c31d823b05aa00d472d80ab1aca036a089c66700363c6c09b805f23ba3c341838113219e3c9c0e582471cb6097e2dc8256848f006c78d8499003e011408a84d100ea38dc3da80350f8244a400a421598aa0a64399400580363c6c78682151bd2001412383810932044c09688f2848f001410a8de91e1a2d3477f81130263006c78d8499023e203a002c2151bd23c3400d8f1b1a12124c2578063218a3c9c12383990226072c76e81311dfe134408f8e370b5e16e401a87b51d42079c3e68047000a062a098c01b1e36216479e863b1bd2072c72d8381008a16bc57c81310f760b54285885b099e3cd44328f3f0bfa15e210ac2150966360210ac0552656199c9b2844723b60eec259821484af134471b4215805e0154333936506de00541ff8f43013e4604a0e8315254d00763878efe8037006c6f487bf095a00747974113853e3bfa00dc01b02263cbc01e91ee822700742548f270926008c77f821503963c32011c2a31dfd007600d803d0a663cf40898f0d004637a481a8edd003a1b44819887704ae4a8479a84a50e061a0a12bd0351dba3c3400d85331e7a044c0118de9003a1b4481988770fe622341bf850b0a56097c2538f2680470f5c00d803d00aa008c76e864f23fe0aac12b8169013d008e2918f271e1a044c00d85331e7a18b41bf862b0a16008c3f99033111a21dc250825e8047006c2998f3d06fe1b4411c80231c6e45941cd8efe8c571e8400d4523a3ee006a1ebceed00360f5c29591ff08130b6476e43d79e4e128400d85331dda196479e81131a1234348aa88751fa21e8429885231dfe334c26f8e5a8707130c856422d85b23bb2089cf0d04fa006c01e82a505360a3c6f48edd1dda357432791ff02d2095a00dc01b1dfd009e1508f0c8037006c01389131db9006e6f4801b1e5e39fc78681c5021f0a8c2528214804f043c72d801b1e5e39fc0138113045a21dc81990591e1908b66f48f2f052e1294270838282273cbc14b8113206621dc1168f351e5e1384204422d8c8e0992089c29726b6411c8d98e36821f043c08984ad1bd1044e0878493045a3b7400d8f2f052e39fc0138113062218ac3db87bd1e6a40cc43d8647208e0b5484d83839e72195437c8c64821f08b476e82631dda006c79782971cfe009c0878307061e3ce41c18f3507ae37a4089862a87af39fc01391ab1e1a0e641eb889b1d423cf40dd922887af3c3400d8f2f1cfe336c1eb8f268c57006c797822d1dba0a5c73f8027195e1fd43de82631dda0c4469684a71d42336c7934383845a3b741318eed00363cbc73f8027021e0c3c79c866d060e191c23f800900660af413b410f870637a4089862b1e6a459471b870f021d18ae14b8705195e0b7c3b64383852e00cc1c18e3722ca3cd43828caf05be1fc440a811706b110263158f388707043c382917b1e6908b611689131bd108b600d8f2f1cfe08b41bec1c51e1908b615190350926085200dce7f045a396c77f87bf1bd2006c8f7837d00723b7471b829505ba3c341c18d1b0fde489a116c05d045a3b741bec03f23dd08b616c8eed1dfe190420486311e4e12d48418de9023e3c341c1822d0a5211ea116ce7f1e1a0df41168393251222d2318ce7f05b23bb42048eff095618c46f482af00660272318c56300ca047c25181c703d222ea204d083025e00e48f743838396071479390fd1cfd0b6677f826384c637a41c18f1b0f7e3cbc38784091cb6138479c830d05b2042c091879f1c6d0b661c18f1b04c637a401982d88813098c6f483831e361efc797870f095a09fc1858cd3021e045c3fe8e37102a45941ac839b85be3cd21c1c3831cb618c41c18e5b04c637a413f865d0dfe10242688e37005a048c8da8f2f09660e6a204c6ff08120e0c72d82631bd209fc2498497092a3cbc793866511663a84027847105aa0b7486e8e3688130e0c72d82631bd209fc085811d1c6e00b452083831cb61fb47e884090c63138479c44098706396c1318de904fe19741868d6b21ee098424a804f07323c9c44c8ea08707045c1318de909a238dc016804d0616015c13f8ac11e5e199425984090c6208dc3f687f10f8220540738359014a1bbc3858f350c7a1b3c1c18405002918c61318de90966199416f93491e6910261318de90966015c332804d01be) (ReplayFast.packedGroup 6 0x67c2d68bd504ae14d22a2c0ef260114d680c90668a67107c22188c28a47015c3b990ee8a1b1e1c22e44d78f1e183226acfdd09c21a1a266c4251f66032423080d10dc9131e0bf8ab087371dac1cc839a894f1d6c00244a588fa11ec0048772892f167c28b44758066115e02b809a8813054c9d741d5829607521ebc35726350ec63ca860c8757173c2128fb30b7211821cdc75b0e8a00121cbc84509ad0e3e2f485cf0c150e1e3f287db27590e062e7860686fb173c9514379816a368a093c093024d0d6e2f8933c8637303c18acbe306231e1c60c42f188621d8c15f841112010a367c98e1d051a3db216dc2c707de0dbc17e831b1fe10b662e890190a790a6642f89da850b3f044508ce284c7098c1e383cb1701098e4d083c3135d097e02e889c84af2f548cc80b2814b0294344425582a62f52124c035287a05d2123c5e9034a089a11ecdfd051a3d8a11dcd9d08964fa45e54173802a05cc0bc80c928d908b601d9420842f1094107421587ee3fca109c1232711081e178825483b31bcc3818f828263082410583ed0b42089a08ac5cd0b210106020894c82274bcc0898f6b05063862089c29d050a37c2087c40f195104361e7821681cf030c8f88ca6814b35dc49240778042006a03ac3610f4901ce2c5905c80ab3f044509401253e3232023c2430db101160e181bf1bc100ae65f803b0a7500a61348838804f092c8854025857600c415a402387620eac205401f8c5a0e1a00ec13300961e7200dc04b014e1e8a002c0051e5e006c78d84971dfe008c0128de900363c6c00f801d10f61ef41888e5b023e134403980771c6e011c7508f0d0b72043200ec0051e5e1c3c00e8f2700460014797801b1e36450c79c80251bd2007c08f802700e61edc3dc9007104e2f1428584f70bee439c0db810e804f011434c401d800a006c012801d0ac612f2012c0271e6a3bfc0128eed04c63b740028f2f00363c6c2688ac11c6e396c17b90dc804b006c78d8075000a3cbc77f801d004a1c3c2588f270caa3ce4011801b1e3618bc351868310ee401c819802909a239fc71b80551dba00ac11b853521e20b5479e86450d763c3438a80a51e7e028c04b875e80ab0aac61440259dfe0014797870f003a12c400d8f1b0046001479780250c5e19fc2688e37098e21dc80384750b8e40cc02a8eff003a342c793888b0a1a00a43398f3d1cfe039c76e8237047a14d48da82db05ae3a8472d886f022e0294049809711aa3c341bc8212814b08dc16a802d22c61d1c09c8095218a4764483402580363c6c012802b1c6e3b741558c2900eb133c79a4023804637a40028f2f00ea009c79a80a51dda015413e8d090c9200c43398cdc814b00140528f2e804f006c408401d804e37a400e8023800a008c797401d8226001479787bd10f6007434141139e1a006c78d80271bd2007c0028f2f0c5e31ac1248e5b1d42138479c86550d02134443b8e37200e044c79392191105044e0138de9000a3cbc00d8f1b0aae227c77685b90c2e04360e28e7e80eb3b7414b8efe804f00147978eff004e01d4776889f021a155c08990c5120e045476e80311b9a03e46a391db04a1045608680751dda0154089912b1cfe241c862889f0aae3c348ed91ec822704342b18eff00ea3bb444f80051e5e342468682ab1dba3c340898e370e1e045479c84d90aa2321400d8f1b00560014797862f200e40cc3d59059047a142c73f837703ba081c0bb4115800a3cbc387801b1e3619548a191b510ea21e42668e5b10fe20544138117061e18541ad867d09ed043600d8f1b04ae3c9c00d8f1b022a09f403a8eed05563b7478687ad1cfe00147978eff2666227c086853526b9043600d8f1b1e4e0aac76e8f0d24623cf413e802b021a01543f185610a0a140c00a80ab026221dc81989f91e6a208c6a24131800a3cbc00d8f1b22861a0c79c870510463cd208aceff1e4e043403a8eed113e1504999805500363c6c0028f2f0c5e43144838399013e02740ce941d23b603e475085611cb6012c282883b002a39fc18a8a42821b0014797801b1e3600b401780311c6e39fc76e8511187901d60028f2f00ea02961458efe80eb0b6476e8eff00363c6c0868e5b00ea029412b410d80363c6c0028ac11e5d01d616c8edd00ea3cd477f80051e5e006c78d84e11e72450c43a8fd1072e095a03ac2d91dba00c40028f2f0cb2006c78d862f00ea19fc43b8875200e3f4426a8e371dfe3c3466991531cb63a8409185b9116e39fc4248f26814b0014797801b1e3629640918eff1582396a03ac0050e063cba02dc6bd1e6901260ed8812800b00147768409009237a400d8f1b099e134479a8d551c6d012678680051dda012400d8f1b003e0a3402d80a50ffe1ef46a080751e4e06fc8678ea081cf006c78d8029099e134473f8f35191e38da052c0051dda006c78d801f022a396c0528ea10b3a3bfa052c0051dda0124146801b1e36007c08a8065070201cc3da87c11cb6043476e90cf00c23c9c0528e7f03b218444308efe814b0014776803b026e00540528eff0616039a08ac0051dda138479c86291dfd0436002822c80b7006c24c8f1a800b006c78d8005055e37a424c801b1e3600141578de9003e3c3477f82ad1dba09f408687b70f72401c81988150f5627e411b86d10a163cd416a8f3d10ca446c79f8f390dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b66b689e88aeb15d45364d5793ce35b45044d5589d62a12696c12b025a130c6964d51805a027a6a3c0f927a535064ed83d3216934fe2208d029923219c4348fc10fb615246484d399a46329c57e4d3589d6304a699c12b025a34b601680da9a57110416392ea9a37329c59a4d17a2061522175cca701860baa198c33128b934463c084669a1b176c5de8a3d281615223c1c783182510ee21d876328dd342e05f80bd13e1342684e820896931f6c2e18b3125fe28ea4ccc5c31332328c5a44d07937e328c5df4ce38d622952648ca19194e2c32466c8cd194e242a2aec4ed0ab902ce84280b28fe710843f94ae989da467237cc7850df11a063c28c90886b10d434046d1801a1b42103c649040d25be574810b12dd21ce3c8927e87371594439429988aa0a62147c5410735007e147801e875310dc1d44cdd915e303a44cc42f113101ce2e780728a4712b42914475895a11d2109c0510425336e163898292c7111c4b14cd585624752145c28b1cad2656217899498bb075c62e4cd385ee34ca1d4c185075126b60db89ac995f10847394c8589ca3212655c42d085e297a654c42d086210bc5314c9d885a10bc52e4c95885a10c44904575879615d2344c5db114a1f944348c8d259a50044cf85ff0e861b0c0bf80df0d11323e53c8ca3174d32162428bf098f70d4c6ab4c6ba0a22eea632cacf147d31561e58c9288330afc20c4c3d994e348c57b4af395e62d245e2c41126992bbe19c8d568fc310b419993d68aeb104ca0c41a7a55204aa0d0c5ef034215d406580c50b3e069c11245758bde06845778575034e167c2624419883207b41b087e095df108c0b5820895d32bbc5a9834f15d12bbe1a183351625204621693d7166113167e483f9102215f2168c4c505a125be1ab896f06962bba5dacc0112cd046608c8ddc8caf39bc7798ef70cae3bd245ac8d9116a2e0a5bcc5bb26fa413a1f9c2b5057600c404d42db858e0b6a143c01723420fca11ec23d1ef63d9c1448e06847b08f414f82868e9f1d3ca254b77a06a325417e4913922630ca376c6a30cc21c4c3764b598c8a0e5257cc4170fa516de21f879e86e3121434a42db84de0b6c2db840a85b70dc413882da8a4f149c7044ac18eca3272553c35506762db2541c34315b9269685d89a48d3f187c34f4a419ca63fb2517ca5f19462d2a180d00d060124c6804839286030c0433282ba910734848a043018576220c15942a585760acc3218f448523508c180428b9e3e3b9c1458ef4851b0a341528e0705223d9a0e4cd6f1c0e24c47c741b38366371c6ee81c91bc127e672f8e83039607246e448018c3620024eccdf90386374228accd51e4a145478847f783ea1fda4dbd24905fd24c60e38e86924b019c6ec49139a563102143c2871be52406247909891e75194631817891770c0432482fa816700545c480b2916b105c51048af97c61e263c48c12915b13b44a2489b86ae0cfc1a88aa6913310c42158a70911b13d4609488b885a2dca443c485144a15b45144631867e35422f6c5ed0c61220e321869490ff104c51f487b806645ea43bc4d90aa121d6467941b125121be8ff82fe90cb0fb48df486183ea4f6242fc765058e344202cc059203d216e212846090ab0dcc96b46118bda1842131c85504c62e9242cc35710b12156131885490b30cfc5b74855934e0f445bb4845a1760f02421c3c312751436218886710e24ffc3d9850c90772e2410b48398b46475a1e0c36907811ea621887a8854b0a9414648239f1e3afc0e08e0690270f2c1e88b78902316940594537858e10949ab419b881e14da0c8c19b03211f2e2ff88710f6626f47138b9a8f3b1e743e5480f97e211cc5fd47ff83364a0a0c8c1910029102698183f7260a065c07e93af08124b5a3fcc9b7148a2e3a3dbc011001205e2338c02f0ce108d61e88147266d08ce11982350f6d1f3e3e780068feb052c0e747f383e608fc1b4919b1ca64a749b893d08fe3111c96147ef8f161b6c860871f28921a4c12f47e3875a1cb49f646b98c3e1ae23efc05303691f3620e94348f83161c5b047bd98e2422a080c43102011eee212946a8f73176c53f47b78f4e18623d6c44f19ed1eae8819308854b0a949fb47a382c2078a3cfc76720811e36218842f150513362e784cc8ef710943994773895e1c7a3b6c44b0f1648923afc4230e6504062168b6a81f70b1c212844d03e631a473393a30da60cac5ac810101f648542d385d2836348547f281b0823b2e345228a2e82231fe408e81108e9b06045da47338b9e48dc2308035048f112412380ab22750b6e95d82da8dfb163c79446f988620d047db8d348dcb1e3c80743a1887a1d8c0f78fc111420e84412402b84a24934015453b8b9610f46618c7b0b2513fe29d84ff28251b465ea94608d77112c3aa85ae8d33024409446898ac6517a1cbc3970fbd1a1e27e8caa8d07167c7e44681882606242ef89948cdb112c3a6877e8cb310bc49e45038a0644ba318c7550db918be05780148b5f17c42d7462d8bba362a315c20d07da4c0a314cd170419185e05581e1253200b400a461582c214bc9648bd5033601ec0f0461189b23b622fdc4450f1a402a2d7c77b0efe1b6c3cd41a18a0a06840ac8ea48b5b063c0cc8bd48aeb15d42cfc0ef22e1167622193268af3227c7fa42578a8a11242e882231f92) (ReplayFast.packedGroup 6 0x9b62e18c0d0bae15ac236840f173903ee642810304160e9407d85c31816175c2b585ff10ce21c47e087b311d225a41368793151909b6a3a8a570fc2298a07dc5c3084a09b42eb856b0bfe219c43488711f82213c3d988e90a2e15bc4738d6712b2146447e8aef18f6248407d89648a330da411f838d0a32347a2b7ca8b042f033c212938f042e08242a285a702b24214331451784da170c2eb856b0bfe219c7e088e90a2e25ac5c280f5151d145e13685c30bae15ac2ff88671f8223a443887b30a2e24b464a8e268a2f145c4458e268a2f51d4533426d92ba033c2b9867d0a2e2e443468bf70ade21c43d9826d15b22bbc63d8b6b1aca301a136c0cf047e3fb472982c9238e01f413692a48cfb04043c680f5170915cea3a89108a2f389c41b882d081e0f442e1846d0ade15cc5fb816d17d90e96276820b147a082c0818c85074a302c2e185d70ad617fc43487db0416346a1d2c5c30a2e302c2eb856b0bfe219c4388fc110361ecc47486fd0cfa234c4e68a0114320b1c22680f5079610ac0c283252832096c1d2467d882619f42158bbe8cfb17fc43887b30cf91bf62eb856b10fe17fc43887b3085a19f622e83cb1779145e28b8c0b147e104c2e185d70ad617fc43487db040202d44338fc111d20da4547867d08420b1c6cb8d488cfb170c2eb856b16e617fc43887b315de28f42ff88690fb60da42108faf02860e3411f8ae28a2f145c2e18c0d0bae15ac2ff88690fb619f43e588671f8223a44b18e3b09d61bf24b1c9cd1a46299a3e5c92d148a234a37ec6df172e291451c467d967a291450045178b8610b428b85d70ad61f2a28bcb91186e28d2105c4ed0a2e040c2e186fd1b2215ac33e8745041624dc2e1856b18e621c43d9867d0e8610c448687e127ae0d1448e896311f1082e08185c31b2215ac63988710f6610c43a886c30cfa1d1455d86fd0a2e29541058a610fc24f5c1a28a6f157e2bcc87f844d01ea326c98685a10ba529862e1856b0cfa29263a28b088417145c08186fd1b2229542e1856b18e621c43d9867d0e862aec2188a810fc24f5c1a2820b12c61e4c524420b86d22aac53092ef04152a0637e8d910b862aeca3a8a5294ab170c2b58c7310d21f6c33e874514aa2a046538a149503170c63988710f66315253cc3ff07e20e4252ac5c30ad631cc43887b310d21f6c218867d0e862cc43f093d7194e0d144ef896313f91ea63a289388dfb145c0818c850df91e5e3a28bba8dfb259c2e18c090ad62aec22a85f70dfa1e5a105cd53033e167c10547978b8631cc43887b310d21f6c21887510d861ea452a83d50f2d295664989ff1c76272a3d4c5c318e621c43d988690fb62bbc3cbc42114762b842098faf040208fc0a180b52701145e0818c851812170c2b58c7310e21ecc3d48b9882db1744067842502d9132e3fb817887d7145c1f183ea8693132c28b41038206521a08ecc851b0a28ea081c797023a040c5f38c1d190a107c2fb8d3b0b8635da081c11d0f2e32142ec8103069213ac5dc8bd719061d145f58185114e2dfc3d78d671fce2f321a4c103190a51d452a42e986920ba2517c4431a05040e08e8797183a040a3c9c0f50415040e642879309d6170c5dc8437145e15ac3a28102945f170c53e89b919451e4e2fb843f0f250c766838a8e823b047418e8d8083634f9c0d8431d863a04743cb8c1d0ad6175c2e185ff10ce22846419475174634f48088b3e863b1e5c642831d183a04763cb8c85023a29e45f3891115022a342e1856b0bfe35d46489175145d2a0648885c30ad617fc43487db09d628e46919205172d29e62758c06823b321448887970b86047455d8a790b862aec2b585ff10ce22846418a8109d629aa540c5c30ad617fc43487db157613ac4e38d23240a299208ec11d063b13ac5eb411d823a0c745404aa389d63012540ca7f0b86328c2758bb2823b0c7408e483fa47a219a18ec4eb1371047648885c30bfe219c43487db150222847e09401191a05fc3a18e0909d6047212bc2250e820492111c31d1749082e2248fc904461684105421181ea4e9c551420b8a8a095c0cf8bd511260494017820a82db05b4108815b107e406484292a6907f03cc03f81288f2f35c48088c85107e35c469f8d988dfb520c3cb86fc9adf520c6d4858f035e197c74c4c6981e635ba41fcc85107e287c60e8a3d0b8635e241fcd71190a20fc6cd85c3261652142ff88690fb6348c07a844d03e6443c1639013170231a42108e670da5366e60e883f9ae2321441f8d9997ce29562e18bd9157629e241fcd91107e295443487db194e34ac59a4a55907e21a43ed8ca70b862aec6958a549b2332146044abb887a2aea6c6cc1d17b9362e60e8bd89aef35dc5464d85981220fc6bec8690fb6329c5984d719afa35c26c1cc1d143d360660e8be49afb30745f14d79939210f455d8a309ae332146b88a8d190a35c42e18d7796e6302c6bac439157535c654585c3087a2aec60447f5878e1fd21f3c6b1069a0f9a122c245057931564f88c5516110f9e208947907ce0baa6b7c07f025935ae0a6814500351e4e3c9900a8f071e0c60c4cf5858e33d26b4c7f702e5359622381f1084a0b1c0678ff111761e7c95d86d324b135762188a8c99af03ac07880149307099c815898285b7000416d4b85888e07c421282c7019e335c3cf88bb1709)) (q (ReplayFast.packedGroup 6 0x6c65398ba10422176c68b41a580ea50b407a411d81ee2ac4a248dbf1a9e01848e340fb90a207b46ca407581f603d464280750bee0c6c081c4ed183a259a03acc090ad617dc18d8b311516060c08181b1166230240818a8b023a2e6c20a8a8b1812060c0f785f706361e048058c3f085210fc5b88c4d035e2ef415f87e5198e01d208ec5f706361e046d68b990fce20741d4900b087e2eea081ca8b0bee0c6c3c08103083604747a88d0c823b36b4a058a3a820717dc18d87810b86040c51e8d0d173610fc66f8b7109da259c97583f108cd040e21e8a3b17fa2e6207dc0fb01ea1e042fb942f063503ee64280f5020628ec604856b0bee03ec18d41038bee0c6c2e184e509da259c6958bf1151630240c185f706361e045b8843919be31343f588a91732361c0d7875b18321e045dd87450d8a3aec361830d061e1c7c9ee8eaf169a393207dc4ed1ade259a07ac5c3190a03d422a80fb034a51cc604856b0bae17fc43887b30bee040c08e879b201e08ec4088b70823b040c07a845501f6069422885f70b5e170c6428c090ad6175c2ff88710f66010485e934d1732389c2168b71273e31e41da8bba820703d407d81a50b86321408e9473181215ac2eb85ff10e21ecc80a8b71085a2bbc0818e270415069607a85c3034a364211dc96f123508ae52e834d1495040e5dd810312cd082e57087f3173106962b585d70bfe219c7e088e9151505761a089ee823b057408e41718fc227c20b6cacf14a5057607a80fb190a34d42e18c090bae15ac2ff886710e23f043d988e902ba010467b89cb089615d20aec5c30bae15ac2ff88671f8223a443887b3151640540ae89ff02da28320aec5c30bae15ac2ff88690fb6348c0ae842d167505b62168e2682bb170c2eb856b0bfe21c43d98e2710d2213c3ed886708264b4c1f5845d17f6259c5cc815d292103d627680fb01ea093407a816d190a03ec5ed856b02e219f412541718b86323a07ac16d01ea05c407d83190ad632142fb81a5276e359c35e858f1e42307448741a581f60c642b585d7190a06949db85c30bfe21a43ed84eb119906962fa81f3083611143b28cff1fba43e49c880e9034a357c86c8da7063e082a0d2cfdd01d211a435e90f919fe17d40f9841b0eca0da433181a50456369c18f94050476187435580a52086402218ccc85183a25720b8c16d01ea05c46c84257830a060c46d41718ad603ec64285f702e24edc35e8257150e338c6b3858f1e41095e0b8856b190a17dc0c181b19ace163c74c9205035d05c62e1856b0bae17fc43487db1662329c51d416d81ea03ec0b6817103620936a398946849717dc62f856e8363170c0d880f502da05c407d85d70ad617fc43388530a3229dc89e8183047b1d0c2a541b181ea05b418e817181f632142fb81710bea4edc29986bd136a163c7909473121d05c620f80fb1b2242042fd84eb0b862a1c6ba8b7082db03d4642816d0b862f6c2eb856b0bfe21a43ed8c3d144105b607a85c3190a03ec9db8aa30ad6175c2ff88690fb634e451d415d849605c207ac15d02da09344a380fb04ae11440f98765190a08f416380f50362213211ec25701f645fc64283190bee1e6c4b680dd0c42398c33486270d6e03dc393872d109a252c2108ac907221d0411e431981f6010412bc0fb190a4ac412b42f58eca113c90a82c70842334494980eb1ab24aa49a790d884af170c28c85c3174229cca428ca2849b435c07d420b8c4236720b6c15d01f6170c642820b049a10940b685d70ad617fc43587d504ae24bc491818519461fd446e893f08a217d4461425784ae4ac42b7416d849a25740b68257819e109487c94831abe34220b6cba10b8617dc5398ca309ca0c640b68bc2849b0e945ec420ba2ea03ec1058217888a340a105cc8501f605741058517190a03ec1058cad042e30742e1856b0bae17fc43487db09d6095a10bc5c30ad635d44cc420b995a2a8a0aec0fb0eca17dc105815d1fca343c14387651fca0b1c9638d5925261e6a0aec20b190a15cc0ae8bd9128a170c10b851882bb15cc1058c8517b2251c07d867d0b8615ac2eb85ff10d2219c21087650bee15bc331824b0592057450f884f0fb60fac5e8415d86d205741ca8c5b0e6a1cdc17a424b847e092a0b8c7650842198c164844b06d207cc91d815d072a1cd439b8e5d1b261b546ce415d82e205740d2859f1099092e3b284210cc60b24225836903e648ec126824b1b2606946ce8845109919f62258cf68ae74814105431d990a2f6a105c20b17c603ec2258d028417082c1d280fb08963fda105c0fb190a0c74105456f8b86146653b8d7516a9145e2e185d70ad617fc43487db1256291446743eb83da13ec9d58d4b02920faa1d2c5c30bae15ac2ff88690fb62e045228a1e863b362c4ae4257938e348c532420b84161ee42e185ff09d652149db89b8841721a43ed820a842328746918b7a84171fe451840fb89da03ea081c33f1f5103ee1d2820b0206170c64280fb0422302c2eb856b0bfe219c4388fc10f6623a412b901114ae2f1453842578bae15ac2ff88710f66264c13683cb04ad09b658687e11695095e2eb856b08da104459a42118b8608444b48425019e30342b5831d271e33a410485a102b2167c12b42118422204c1364211885210ac4c9889912760b1c07a80cf04220c9467a82ab0249) (ReplayFast.packedGroup 6 0x30e59887ad14761e4c9638be31832030c1f5853b17751e4e9638792834f069c51847f9a6121f6427a8fc1180635845dc47c58f8a2caa3fac24f181204440d347f3a58e2f8a3e5d3b717f11f162b28b248f73400c51d47b58aca2fea3d6d01115151e9e0c489948f3705bca4f856526be2eba3c9c5f70f5a317a1c4cd19119d0c161c483048f1b0a7c1518f06893f127c788478986962a6a122c087048914ce29989bc8c4f1a2c34886268483021412047878b72079a175c4130bee0c6c3c082bf06660bac35792b280e301c45704751959e28ea39ac04115151cc605580148d9f07ac36745ad94a62b3c4e44337866e0d041998a50866f29d419b8a4e830f0da42118161259216b42b940778bb63f049ff8fad043a24f4398818700ed1b464f2834d13f515164fe930915e113165b4875b000a2dcc3a28b468793188ca0b404180822e62074c8bd23764ed2020c0e908a23eec0208be2866b13d4800411d866a0d0c59740e98082163c1e48c1d17ca03a4a3f811c879301049dd88ac834f1594514411d8eb6088c0024041823a2ce40209473034d037621380dc832703dc2f98c3515620fb40c6819317aa1b4426293ae834f04742a28735023a01043a8845501ee51fca3d8ab1031a064c2ba9477034e2f544e98b83141e281c1e48a028ea3010439a811d0b8a104c21680f7156251dc0c68193034e15d405a85930fb620c422f87e106722a4a2bacc3507f22ac462592a70ae91cd608e8075134115163c38b9a823b04740208c850e6a03a45b48b47051e51cc5b940e988920da4983819512b61514074411d808251cc08e415d8666057239bc41106664f1208ec11d008202e42c7c0751375047622a85f70636010408e87371fc24b2406580c50b1d1cde020811d01ee51fca3d873716662364a3b8b2d16160f2454f4737885a1f8441788a118ca03dc2f9864d0d8634b4271411d80821cdc0d08d670ea21b0c0d0947502391d4603a85c3085a1e244c3898f130a15943a8478980ea10b43f0882f114219344df47378e6e2b3c03a898a808301045b8473580ea265a020cb9912ce11542fb8735067e11542fb928100824af239bc07512e11cd666e804106351cae3a28c8310ae2cda1e4c3390792030237ec5c50f0e10c43e246e392b2320c49944338b8a10ca18fc6c3216103760f9876508a203744b68fdd063e43e2154d2ed02c60aa236ac7810896489466e46c9831e50c21d7c6c513190c7e18f83ae8d8b125425084a31c151aae73a8e6b0382371a346c061035901fe044807f002919f63a08ab08a1f143c1db46698cd2189a33bc0f90dc60ca2331c3f907fe0eda328c1e303be024c2c646198332063c95445af8d2626c22c7d1730b461684113822507ee03bc2cf872b028115d604291728ae7077c04893fc8adf1b7c6d5456b9282036c80b92aa81d703ac986415786de055c9474559850a506a2a4c34506662a92118c43d1f8222844cf940101be05fc97e93310461049685c91bb02490e96049858903d10d9e21d88a4862f02440f3431398221d6c5db800485cf0afc3f088c505cd08c62238982817308c404280b881d303a4048815503bd0b9609282c901e60052154c5ad03bd0a9e07c8d42846330d455883f9031a064c2ac9172818310c417240b9956203dc0c6819325520492038c0b50286152200ec4130749001e19c84130bc210c43b1845f050a20bc4188835063207fc7e088a1100602e40609401043a4b3464681330096007436486c706260c5c3d380070f6a1e941d087250c320d9c11883cf05520a9c33b807085970b2c99040f184ce0fa40788cda848301ec00a40f181e203ac120801482ab05548c94549847e2902164c2c9254d14ce3a289a68a332ac407b8061230e512228bc78b224e4a6c36d90bf28921c7c07988968993037c09644978e3a30b438f446986a24c6a233c467079240ba233c979079e266a12ec25d105e10d62168339086911161e489a6886b0f2422c428588621f643ed828524c10b361f882cd215d105681b904b0e410fae653923d0fb10ea62118d4f02b22f5410743a5a8360f3c8ad41b1885a0f0c1b08d150361080e2e580c3040627ca178c33307860d84178439589c6130c24491c687230da41ca431d878610d218cc5cb0b250c4607b812a861f1bfc796430d9dea3bdc24d8ef285eb104c2f086f88533199425e424d853226ba125cfef03fd06964db83ff16b103d65c48fb280eb03d403a81a50f1108f61e8840f08b1084601a8952836310442168650834b03d403a8781190a0c444a68781062230242b585d7151623a40c187e70f5e08f485f410389a2132424b4075820601d445780f481f71f6407d87dc8207040c07a8075034a084445780f5083e06c2108c1a500ea03d42fb8cdd0422321407a8c090f022cc454584eb201e2dc421c8c4d0fca1f6c6538a368423107407a81b1888a34420d2c0750f0603d203ac0f50f0201d44a69487190a03d403a81a5036215ac2fd878114ee060c91290bf0896092a0d8c5fb17b1069603a80f50f0232140d281af03624f04108856b041642fc125c7430bae2e9453b8d610fce1ebc2a54211943a29cc5d085db0302152427287e517861f6c6538b1105ea31a47498b510db642fc8498e9f061a3a420d8cc85034a06bc03a85c3276e06c410582631d29082e0c2818314d1))) (q (q (ReplayFast.packedGroup 6 0x2a40c381a712aa30245148b250bae400c27a87cb049d069e8088187020225545928a290b8a1ec45b14187830e32c45f181a70202104c808804128361f6c41881b10c622dc20d8c6511239069e0c38cb1143e04040c38cb10152404402088cf0a4a17dc35d842907ba2d2441841878186069c0c38c090bae15941cd900310d21f6ca0d8afc830f02a422885f5020206c41138c0902fe0e6c4338853166e1d0c0c3896c8363287c0d380c31812175c2b2839b10d21f6c0d8941b20062bf20d8cc09073621c43d988690fb6069c0d88041081e18c42a241b198120e6c43887b3034e06c44f8834b07ba46c421441b198120e6c43887b3034e030c4f38e3d085646c450141a7820225740b7c39b10d21f6c0618874815302a40d385c502de32c480881b104da0ae4278848517810ae637e84f1090a2c5a136c26d17a505be0d380a9057205bc60493bd058a0a3c58242c5a6121f644508c83175d05be5fb8b270bae05bc80142b9a02201040d381ed0152040448c895d06ce2422136cb270f622d920d8c0a9020225520d3ca29015304040d380a9036217640b4941b0fb621a41cd82e31812121465894a68363030c0d887db10d20e6c6048cb117c902a60d381ed0b82040420990110082506c0a787d90fba1f6c4508819106221a40cd839b1812065c13687630bb210c465d8c73191619343a1865b0ac61bfc86184f9102e1a8415c844907760d7c41280a906121b344408885058a20a416b87490e460e1215cc413126e1bf43188ae684db0104a0d87db1062053c209826d0c622dca136c455192a0b4c64541b1a83624b463f8b00834f4ef40d881a71962287a0d3c5c1147a17640d385ff10ce22846048c83142906c62f98fd72022010413685990b3617644fa8a1903622802136d01100820ae4080833518121704443826c866b17042eb856504d90ae62168431140109b6207845508de11b429283c311910406a399475057240440808c1d28fe07b4020826d17ee2eb45908b5f05e22f22136c1ed04da0cd45e9426d84da0dac5828acf16850dae6418fb503350ae68088041020228b4a3a8a13057251fc51342b9990622ac3d9819b083109b65938bb1085606561e185f88203170480880410572506c20b87d90fb62284418886906d60e6c02085c104da0404293845d1fae06541e785d50bfe158c2b6857284db065c98281a90082066c13685d9257231cc3a185631082079c042859e8ae70c5c0f380931595149e0cd8b450fc22c1a15ccc1d202251fca3a82b9146110a61e18a14866b4044a3a8b4f173e0cd49bb4419983a286a060c3c301810dae60e80c306d6149c3b18573202230d4a3f947508522c445a88419174115ce020924b16f5149e1b5947f17b90dae0f685d70aca13ec5f2876302d2053ca3a8ab102fe1cac58192570fb21f7440b88510b2d0ae60b480f7156205fc51e82b9100e15d405a872b13d227dc508947713aa08bc39b42b990a60ae21b3d3bd12b224cc1b386e2866b2c3c21d8b9e82bb05743684187866a259a0b4d011008105860c4872a818705841bb80c30e6905860b48161189e163a0b4c0c302d22dc4598875117c505a61bb80c316e210e42c7816102d236442a080410836061c2b185c30a4e0bbc0f1809100f60dac45c93fc8a4f05842c780c31b222dc4665852714761eac4b3452789da24320c3c5c30b1e106c0b080c316e210e40b482ed02fe061c2b983f708c9061e0618b7111fe259a0b0c377018601045458d910b1e1e8c3da879302c2030c5b884390a4e36442eb858f0bfe0bb443881890f6628ec0c38ba70fc22c22328c7e1121905862938d910a82163c3c986510ac6069c2b4856502c2333c5f446518f26163c3d180c316e210e42938d910a8217dc176817f031219440b0920514291e4e2c787a31b221e6c3c947a3a48a06aa3cdc54123991e4e2c780c316e210e42938d910a8217dc47f82ed119e05fc0b087a305de12c42c647538fc2231439b452786ee030c0208a8b1b221ed459880c316e210e429385c51b2215042c785f718ae0bb4434817f0fb61d4c0a186508a4f0ddc0618d910bae15040208527293e1e4c40145278b8a0ddc0618d910a8201045b884390f360da43e287ab1522315c176886910e205fc3ed87b30ea61f840a189450836149a3d5c7ab23f91f162e287c48f3710e42e285410fe61fe43cd8a9105da062449b479b8a821e6c3fa47f98a821fe23fac5c503f21fd447f479b8b8a150447f93b70f351f162a087c511fe2432401c3770186010452947f990061fe449b48038b8a15042fb818905da1fe48d647f3887215043e288ff05da062448140c381861eb23c9d00311c5030e3c9858f0186313c51d479396621fcca4380c31006163c048882d0ac61e4a416c5c50bb617fc1f0886901be1f6c409cd5b0b25200e2178803102352bc4184803a7ae0d1457047938f2605fca058fac8f27024498b4615a7ae2f1c1a289dc8a1b15a451240c3a022030c54542ef83d2077c2b182ee8187163c06194870a1a4bd47f0450d8f26030c808858f0a1a1854a4381870f36302230ac50d0ac6163c0618615290d14362c780c316624b1c5f18803248a176c2ff883f0a19200e2e188028a1b10442ed85ff216e14341a68bb89007104485b834d182914ee65383e70fb62a24434883c80ef1714088842f00ed) (ReplayFast.packedGroup 6 0x23ec3a1825b04ce081449c4077818624ac21785c501ca038c03b8ca681c70d142ae82d311fa17e46c788428037001c00d84eb1215006e05b804b000e030c071801b129e043411d834d11ee44f419684850e86099c4ae8b951269043605b804b01cb10bca3c401b8186038c2e2824f00360d3403b88cc81c70f9c49340778bb61f643ed8fc1114221a43448fad197617fc2a1895c803710bc2ed84130b8a42dc645845f00ee05340a2882f10623f043ed8fad043a006c2c940b78152001c471404b89da001c46740218fb2506c4ab400797c6008405b810d000e012c2ed80e30b8a2dc456786db0be2212ca2484e3098635f42ff84e50ac62c6c2b5812681c7012c003810d004202dc06186db0be222d4425944909c6130c4fe89f10b86030c19990b7141a069c2b1822f0ad61a644f0404b821a0392003c10d000e024c07285c30096104c5b88acf16660a14409404b815212144888ca9018627f44f885c303de104419982bf0fc242dc41781a71f8222847d6821d0096038c51e876319764b34412865b0a861b1c09a87250466281a072c0a90b5a297a003c10d016e04cc0a880e5159e2ccc56784130b8607bc08581b7050a164c05a869909ca001c54b40e595e22dcc2e18ca70fb21f6c7e088a110d21a247d6883d01ca2da20a8c5c313fa0544207815d06661f8485b882f0a1a13942b18a3d0d0e288a0aec4e513d9054606184e5140904ce08680a9026605b45b8413389ca2712086c0211a8615bc36f8d33001e130c33986ac81cb31d42a18cbb17e5008601084eb17c100862758b2f004213ac51b8acf16d900860728021016e13ac1718b2f02a2057408681870266062c1d38c0283172ecc2428ba88267124c09983a7177104360ae842f030e2ee40c5819d2852043456e418b87d6301a0c3c42f032905760618b8d09ca12145c3415181862e4c2178151194e04343ec8add1f8232f4a144151863a2ee2099c1871805039605480e5150903ae0548a528043008409981510b86176c07585ff10d21f6c6538b2e82a3170c21785db01d610cc1f3834115e104ce054822b02ce13ac5288c9d28f1008605b85c3004103ae0ae82d8804303ac2ed85ff10e21ecc43487db085e0bb41f083070a16042c0db802102ba3ebc6b5859281d702a406182b902ce0394528853b194e1f6c41888690336315c53583a714f903960548a5307ce059a053c7e114bd008602580c31aae3ebc2c9802102660544053879c816f2f8c0b480eb166228ec160818b17f501de03b84130b8a10bc2ed87e106660a144178c8b04023f04450814d028a02dc7d6821d0ede150c07287cf226d01de0f782f1033601dc417418b88261bbc21785db021606dca0d814f0fb21f6c6458fc1106221a419983451f5a08740cd839b03162dc41618ae31a8e2ef2161cc090bda2eea160c0c3173106ae1e187a6834f0ccc3a984d305cd062e450804b03de1d8c3b8876f0cb6069c412818b07420d943e841a785820b0c3b4418b83de1d8c1d0882506c6062a075c2e3061203ac2758b2328361f6c434839b09ca2ca42428b1881d7069c0b482e307ce2fe40d582e3061210bc2ed941b029e1f6c6458869066617fc1cd856d01d62d6c2428b6681d710bc17181ab0612053c645834528361f6c418819b10d21f647e08fad02fe0e6c19a8c150dd6113c0758add012204a458f81e4866b1a241f58bb28613030c18484eb15f50c2606183e717250b8e2758a3685b3030c2758a088573299452683e7138508ae19b822a834f02a406185630356069c15c8a770bb617fc43487db194e2c3ca0d8af68573287c0d3c1ab0ac605a42ed842f0bfe0bb4434887102fe1f6c3d981a7081e066c23683cf05720b640b8c17113f90b6650b942913bd0ae6a0d8ca71649069e2b181ab0bb6069c10680c315fd083667985fe82d302a45454167815227220aec42f0bb6103c85b85ff05da11b4438817f07860f3c3d9842f02ba059ca148a6d1771059e30a89ce826305ec0fa9158815302a4106859d026205a40b3808d03d105a626a8168826308340b48131276e02a42c4894e841b05a422885f5015207cc06182b906b6083431585d11fae3f749c892ed264e118c73180fd007242a416c85b320c108360b4845105720d6c06184271fba041c228930308a21d940f990f923a6063410642b982622ba2136d03b116108363108375277105a60548169181215fc0cb848f260a03f480b81e282d313b415c826d026202a410683ed199617cc9de8169044e251c0bf893705af0d841e19090858b089c1b083c318750ae613680a902624bb410683ef153a0fb40b180c3267600e42ae8589163a13fc638426d84da13b415c426d89da09b215cc131121909b6098896902d204c4467826d03da04c464188a50876404448e426da77a24da127c4eb12c9069e0618a0a826351cc09841878ad22fba098c13128ea2eea098c0a928fe18a40d381871466362ca3f80c3171e04c45954187834e51fc0c38d8c834f069c1278763086e320c452826d03da40440208361082e1e9460e8b55057e2c52136c1a7015218a46c1424f9b02069e0c387451906229c40e90110082131c42e41878856030c0c38b9b032a2cca0c3c0a90c5228f2098c4370329030620780c0815302a4a434101801a057c30b81308153064c0c381a7015232c45e740a98202)) (q (ReplayFast.packedGroup 6 0x1de6098c190f0a2f8a039cc1315c22fc40a28b30805701dc69f818700ee00ac039810f02a2314460c8a8b177617a422682c482a3103c2ef81ab1775043e0398187005601dc62880a70a82129a039c18700562f8c938807718a2150454589671832177c217810f166234644178fc1114235cc10d87712572037c0bf86c30e8601cc2bc410f888e05a4637402b805601dc5f18bbb12ce304c1ab810f0f5900ae6098be3005630643ca945512cd00ae4b3818724e201dc2a08be3081e304c54583570bbe10bc7e2845f01be20bc4188fc11012403c10d817f04022b840a8802b16610806223826725ce198c5fa9151065d00ae0f8842518de1eec42f8011005506c60038312834f001c56d419b84ce50aa03bc18725b601dc5cc41899faa089c060c3ed20e101de5b8818912ce061c0cd833f24e201dc5dd8e23018101de03b8c188337061c03b818924e215043ad87d7033501de4b38189030e06c419f90f91fba0eac06f817f24e2069c5dd842d00ee20bc406881b10ba1d0c6ce831f166106c63eb8be2834f1e041c7419b814e00120c4cb71151606240c38967081e177c71188c683132f8c0c48195a4e6061a0c6c7290a1106265b88a8b12ce06245f1841f01c206347a88c1304422eea0c6c96703121e047658c128317001c4af418997c6061c8138c18830f001c607417d800e2f7a0b8c3ed044d05be21281f102dd05b616384470f3e1b4c0b6416f8f321b7c0b6c2c7088e1e7c7fd827105b64aec17e416984de3efa025c6eb089e4c62015d149227a1bac0154041827605e2003c04b137613b4020800712cd00ae015821480830104a4341678cce0ef2088c3c3022104069828409032e04020b1c7a912d1058602981ac82bb103c1e7835108b1044620793f481df1d8c60c40419b224e5c45793970081039e5dd828f183103760738b72814f029c5f240b7829e11cc64b9256808317dc020831a80e3227c2b740418b1e1e0480780b71476037420985c30f0217dc5b8804115160bac59886d5217e2eec3a18b951ac22e643f28fc10fb620bc0ff8201086a01c2020c5f508a225b48e9804101de3f243a18bbb15c2037c12e40dd8f0217dc9e38a8b0daa42fc5d28743031235843f387af0bfa175c2a5404180820ddc06e40b7816e1e0c3c091a5115e02de3c085f7016e028c18d40b78b1e17ec0888b710f0217dc0ae842d09ca2fc405b8bfb0aca058454586d5217e2eec3a1817c82c3010487c896d23a605fc3a18bbb166e207c42e415d8bf62f8a088c781201e04420abc56f01f2350c44f41118f0230fc18a4055920e0152086cd1d1a49001e4ba82a712ea04342e2800716e210e46a18da301be4cbc2b18110800f001c05c8a8a81df3f7487c80ef031a4aa4978414da0b61012099c44727dd043651d8007019e109410481530f76308c17240e983221582061c27d01d1029e2a08222805732240154077881e029a00dc42f003501d606382c8809706dc03a402b87fe1f8a003cb3109da259c03b80070b12049a003c007005613b44a8402b89e2259c003c1690bb604342e2800701224bc40999476800f34d403b80c30056030c5cc800700ee028c570822f06623b347678b71053e0f1415090811bae2eec76a83f1010a012c38b8cd724b904ce05a80df12921f643ed8fc110d208642ff817f242500ae12882530056002430d897c821b001c03b8ccb147503ae3258fcd002901de03b8b30815303ac840407797f605342428133000e02a46048077083e2a2c8918da9021901de03b8c0902de30242eb85650f71054635880bf05d104ce4468132829b2fc42788132828b08bc33c8ed4826701dc4b340e581ca39041708dee81cb3d5c6508f7e80ef03942b1812701ca04cc2b180c300ee02449789477026b1e1c0f4407797d22e2c2b1807715a208bc24a84a322fa3b443df8dd6826703942b1856d17e2049e0498d43025e04460498787199d03ae1f880ea81cb321407240eb81f24972072c00701d605a407285fb1b5230245fd810d983205845dd40e581ca05a2075c00701d6085c2fb9399000d03ae0548d5501cb28ec2ed85c30419001e0038be281c7191439d40b782c60e9203bccb5237648e43624007800e2cc2010c19d03cd001e6428c090042001c061816909da259c20885d7173206ac5dd804b02c6419c5ea807b0551008660485c302d2008405b87b5082242dc03b83450666024455440218f6a10bc2ed841107c242dc17685ff01be0d2c1a2817f10e21ecc01040b7816e15942b482a717d102de20890b7068a01dc0488ae0814f10ac22d4077885e17dc1f082ed01be05fc6a1858d03cd0086061892911f2066c49b94290361001e0038be2803710f421c8b56800f001c00d80a7022201dc4864007814e01dc00d85c50bb6001c06f842f043a3f0441787e50fb63ebc0a182ef0826117c08880c30fc20d1449588fb0042066c0458939123e012c8a440a7815201dc05384ed11ad029e054801b00ee036447280bb185501de00380770bb6037c217821d1f8220bc07c8b310fc22dc203bc0eb0152006c00380f91022029a025c18f02ad006e00380df0036059c2ed842f043a3f04417838913e1006e00381670bb6037c217821d1f8220bc07c8170800f001c45684ed000e243400d8007016e10bc02580c3125601dca3c8333123e0d142f886dd065a) (q (ReplayFast.packedGroup 6 0x51d433e89aa83fb172c1cb81fc870b00240068c4903590de6323906486eb019c0d3436b82c62572171ca4916650b8617182e1088a26ba171c2e312fd01b60368bf086cf11cc5f843658dee3bea1b1c3630e121c0477b43639e021c147984361837a26ea101c20311e1094646a88f511da0b0c478424f879a2dd2117c22f07aa0f4c128422f845e0f44127435fa3fe25ca1add28b02890d363878fa4869311fc6dd847c868b135c0c3417d945e05f20cdc44703350bee7bd870f1f25012e163804a846302342ce415da50e2192088c5cb109e1f6c9d581490ace13ec1f18349100902a619a810b1732061c5f1840f085e0d145fd89bb028a02a451d85c928361f643ed8fc110620574570823116e20cfc8fe82fb1cca0444604878118d63062118d41b0fb620c43ec8fc1081e314436f8c190bc2267c11880df177651241e19481283230243c09278868b2fec5cc8be3058630241a0c485067b13a45f84335a28a061a199c7911965009e6ac8026852701347e8832c84e30cf44dd42538cbe14ca0a7cc1524da2ee2092c2bd255a0aca054c14f147501be9cb806e80e705dc28f925080df061c3728293030e110492980a90e8648141a0834506462a2c6048c19191a229445487db0fd636b44dd80a322ea4adc3c88c1307e209c409292b517f6094c03786a906f201ca191c61f1d1109c63778125240a02a4220818706660a4c1f8841d066a4ad413887570c3e1ae434b8253069a0c8c2f2910502561cf43e08d50869b0aa4378834d06fe3e143818f88869b3b5c7a643459b5228ea1a0cda914760d0405487431832323445287db22ea0a4c0c38b3124ae45dc5fd4341830e494c545433d82ee06ca199c3c922390a86646941511490a5e39c88be852748145cc41278b16049a092c44108ca0fc467340a98152028c902844721020fbc1dc8323083a099c0928333067a0a5c1508ce5052612cc8b042a18d861e0484083ef083a111c19e87910f1e494c1dd817f05820a849378a8685431ac4598429b99c22b7a14bc4470772099c5704293852e0a4c7a782a11eb10a4e14d82931f010cf619e913d27310cf6840841d240a111c1f783b90646099c092871706790a5e7ba8f91052e3d5219ec1a7066f2d0476a8eab1d9d0cd6223928c86671c5435e43318cca4bea197d04b07f50cb632e9156832f173484b410182d24cd42428187032e4c14080947f196249c490b81e7042a2ed44c884e912cd09be288826e83cb1e8423e803303c90c7e20982fb998218c20d2c42105fe069417d431da04642ec3bf431b9812493c5fd42f593ae27444e089e30d020f544ef82f515c50a6634b82990d390c567638e1d03723a32189c76500ee01e2186cdcf1d32072c74a43098b4616aa183cd4115650bf6210839085e3119c4d1899c844305dc11042eb9d3a0bac6f242ef891e12242c842ed9a020afa175c1b91cf10ba674d81b91ced0b9e74f81b91cf50b961728edb0c6e3b42172c63b0c723c6215cc64705710b8e16d8ac685c30f541e68ba48437086c81a42db87aa0f2c55e41c783963a620dec6ab037a06e40e38e98837b37840de8dce851f2b8c56a828f15790b662d29182803b00745f142d78b4a4622169c83924ed0b261c388e8846b104c11a425589fa14140bc42239f161c0c7c340a78446029c5ee415f930217a42e7825502be167c2be42c5a06e21ba161c56707a2052c37042c1966a1ac460b41858306061453542bf994a30940dc8cc48523100c000838c838b3c246f281c51cf1009e210840b21b2009c0668290857300f424142a98e161bfc3878fa0854f141496b829d8eee0fbc17e429187de4dfa142c4b920c509be24d85771091001e003854884bb001c576425b800e13da128c00716f9093e0038ab48467001c54c422f800e2b0a115c69f1ff108864ed89ad1ce1087610e8297053a30ca10ecc41052a358a10dc585240d08666f581b91d01085e66d84e1288d04562f3860d022a182a10ac0ab024650e2104c2c7289e3fc20f7c5571561040e0a485c90ace13ec2ef81ef01f6040c6a5420391de0f344974157867a0ce44a140bf817a02fc4e741199de2046471540f18216051205cc4db0aa102de2e78d4e803b001c60780b9003a302451d8b99016e304c1a682d50d7a1ac477c40b78bce449c3c5929b0f8216fc659856317f602dc5f840b99812306405c8b990bd203c43c08cb30a32182a078d271156205fc16b8bba8173007451d8b990172055c03b8795151618342c38bfb1826506c7f78d6c81732e6465580ef16e20ccc15f8202816f13ec05b401d9812001c607801d01722cc200ec0f11732082451d8b3118322a2c2f3801d25622dc200ec341085e1f045fd941b003a1f645708fc1012213246bd420981e2304c28b8c18840b024c34e40f1981208245cc876b0dde1e5451d8b31017217742078785040a1be45b880f11e020d4c5704209800e303c5cc8b31182649d405c82090f0232cc20a820d901e32da104c1571476103c5458b710ab22fea102ca8b063a2eea100d2a9025d03060158c09260a030498141ab9a0a061a0b7c3af0d8a127c24c8f94822f045c08f8dc082d3160c0c341518e320a4200fcef11dc23a4c77b830d003e3bf20a2c1870b9e00ac93b8c08805700ac96d8186805305bc36f810500524fba015cb9900561e04087d2c5030d) (ReplayFast.packedGroup 6 0x347c84283ad12ee0ad2121c5cf030d07ee02e83cc82af1c2c1a64117858e111c7f284ca81532a2c05489668097066c0c3811700960d1a08bc157022e12143ad4157830e045c0ab84850889055e89e845102ad045e08b81fb2751045e08b82e084570b041158ab9078e2aba115c9a3049d07ee08581170141066e309835106762d5208bc2e3007f07ec1f881172926045c0c383f104de066c22c81fb007e00148a280a30f1e0d0c12c85bb04560aac84f82431992115212cc10b228a45dc0028901240e096480682ba84b3025c15584e1061e30042088bb9073a3ba2115c18703f60fc48a28459033609bc01f80a30f1e00141a1811722ee16ec045809709021044869838f11063caa08bc18703f60fc48a280a30f1e11640cd826f007e00141a18117228a028c3c787ff278608ac6908641213e09646648b7084b3042c48080a4845745143329462822f061c0cd83f103f64514051878f08b209bc01f800506860ac42428300807f028c3c791450eb600fc242822a807f028c3c7875b0ffe424c34f87430f02451408593610576009404b835f226619bc0f187590c4a1cb435b825925b63eec68f815507f2045c06c803f22024b2a12cc10b04b203c421d91c086bf0f7c57a825884df061c051878f04de00143ad917727b509be0c383f101461e3c8a281fb0336042c1a1838b04de106c8bb86c084df15040db846507ee45dc36081eb25b64f2411f873f1f560d7c06c826d04dd0e2e8a287ff22ee1b040f586cf04f6025c7d5838b05650fc60c3819b25b207ec1e1c10b154e0f0a1efcd4d22ee1d6a0fdc1fb030e028c3c78c6d069f039c60441fb888245d40788fbb0336042c36081fb069e11b406c8e2b1c5e38942899028869f45d468541fb830e110423283f1081a028c3c7878122ea4514078845902862a2c609834f13e2342c0fd87d907be2cca239d3b515c111b606c8e348337066c1f5c58b030d066e0c3819b0b064514051878f08da0fac191875b1ff24adc14083ef03b6321c2a9846f861e304a1f5c19b0b060014237819b01461e3c8a2858307d50d0e2628343029d0fae1f5814e88db066c051878f228a160c604846d000a11bc21e8355029d11be95b843f07de227c1dc446d8336028c3c785830eb634dc95b402b805630220cdc1870b06066c236825f0b7511b60c3858305c6066c140445b8216023c85585ba868f042c1a38c51039911463c590be8337066c171cae106a22f8a0cdc1870336042c2c180f101160204827823b8bca461c754419b88a211640ee81db0102161c2c1823b18a2042c078808b08b21b7c0cd82e3058e1a9c236423b8476116c3f7846d08ba4e4c41082ab064624c211dc10b021202c4a3283ed08de08ec73e8801092111be3f784530873459c21c446d81522a2a233d011291e40445aa90110676184a231c5831ffd11660c38459228a49c48088c61020211763ad84c5000a0cfc053445988b2114222dc85916aa0d0c5f041578216226c0ab4459a0221f3408ec11d08ab2db41a78af088a3304c1ab8be2868f11441a88355068e2c4a228c451069e0d5c54a44518f122b12222cc090eb600140538351087b2af43a28ae285c730243ad8005014e0d2c171423387c608cc6fb443ba87e05ea21cc89f0779075620781d4886f3c2c6f381bf1d3d10d6a2490c08383377478281c11d2910ce19e88e288570dfc5cc42758b2a09d444844298e4e19a2213c35115c1107e0ec8c12883318340c3441787f2509c43244159872145208bc0d9022d104661783e11e2109be7128e2f1c6209bc71644099e3e08cc78943af8f1632ca0abc409075e23c40ab8914875f0ebc1a18aa088132b141d7896082bb0fe41f6815c87ff124c33f425b8926096a1fdc49d17e101ae0358bf087d713cc5f843e789322fc21f1c4a317e10f862508bf085a7160c16942cd858e0b32086cd9302190b1690582c487bb06dc6a0415f82a6057a196ca2f17c5055e19d8156809b0134196429187ea0a42142c641050903ee2e380fa87971ce472e433987aa0bc61e883cb15590b0623382f112f509762e79121005e224a119c49517e1001e003825d067208ca132cf750e063dca08fc57117e101a60348bf0822f1af49ca8e3319c62a1a01fc6bd0582342c71940018002045c3278265007e04b40c5403f8c9e00fc81a85e50c1e12a43034001a40e000401f8c1f023e2eac3278265206a12a41b0411fa06a12a432782650a620d8208bc64f04ca023c08b803f023e042c4dd80f12115047e32782650b75045e81a84a90c9e09941f183dd023e06cc08b8ef0823f0f7481a84a907c2047c7b881c11d6106ce2dc81b287bb193c13285bb206a12a41ee811f03963bd21eec3dd07c7193c132808e87bb40d4254864f04ca06cc02283dc87c3193c1328ddc87bb16e46e743cf89c21c7a1e6c665079302e424843c584a6374a1d7c351075d0f0e5548a8311f10ebe1aa833b16a50d96043807d00290d860f481b3137507860f0836085cf0b9c6f3430f861e1c3c1b243ab8e221bec7bb4299853205ba1d3c9d9039606fc75943a58c4e0af209ac135025d05be0b784bd17e1063626f80b90a3a06321d0c4e717e10e6e38687111ee50e5e5c983d117c10e4653c90d885533be43798efa83b30aa40ec8ef8871f133c789430f861e3bda1c6c07b20fd0e26280853c870f))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce0c3928b028a03448ba826303ca071c21284cd03e21e5442f81c100c2408202cc18722ea071c15d80590d2607941be4059830e4a2c0a280d122ea071c13181e5099a05c40f98203054a0ca402c81c08407381c1f18f8e83e7061c2e78781223d070e76088230396070c6ea41ed84aa15820f2c18725160514068917504c60b1c26681e50b02161460489671376309c05480a683cb061c945814501a245d413181c7084a0b1c5bb834c83a743040c341c7830e4a2c0a284250b9e06fc0e380a10b0a19c423041c7837e12c40e341cf830e4a2c0a289ba838f061c29b928b028a115a0dfd221030d033e06782c082e3061c2129294814f1d6c0d780a71d7a3de410583570309029e0d780a7029e094c1ab8eb082c7058c12b8ebc81a3061c21285cf01a211820b3c16702e105ce7d9818681a3061c0b980d11f6505ce0c384250b9e083c06482c7088e4a2c0a283251f960edc1b7805d02e506c634e83c70d29069e0488204834710fc7de41a19002467a0cec8bd283e4ed20c9cded05123d1a0c5c89d001239820c4c11b06d905fe4d581db1561046e019811a82fb1b7c3f841719b9e306c0e0403b85660aec01d92de82cf01940e081bf038d042632390ee80df1fa44cf402187420cf44b04013830e45dc0b381870042022c2c18c45010201bc080814520ba07940bd8013287e0fa4084816ba09e259a0b3c18702ce0c0493b4167830e160c037819d03ce31140a28d3080df17ac0c38583033a49dc169875500de068c18b838d07021f0430681e7188a02140bd80130272059a037c2d700de4b041d8416784b20e0428783ed07f210fc1d8816701b60544137416784b202940afc71904dd048634e83c70242059c34a405b80b61c64168938482431a741e38ff8823700e409740fd8eb60dac00240bb830e112489d80bb020e2dc205dc18724e226ec08d80fd14762cc405d8be3085a08d45cc40fd830e49c42f4844903e6173c399913b03524e44113840d07ea037c604817f033e3184962905d01fa1e041968563085a117c41788351066214c3e487d502be02d409080690e7a137c27c8b990a8e0f442ee81cf02962ffa0afc53504ba023a08dca2f1476042c06c8fb082230dbc28740c58bba07b46d687e50fb604446a540c18b1626ea057c3cf0259017e1f38de080b743541e38f4480a7243c02d405188363eec11f874b0802499a003c00700a20d6c2f485cf0182057c8908461019603148b9817080a3001c07881930315001e0c38007016e014c00380b702d605643af8423246e26ec0578b89273a13340288a2f0b72017c08d804b02fa3954771830b11d60a246ee417d91de080a08dca2f05c23bc2057c051000e02dc0b5875f084648dc2e789bb145e07c4114818901ae34bc7788ced1bb602bc0e5854e80a706841c340079376001c08d805302fa019c570417d821601442f48a2f08ce02d40be84492276089c84680df02fe158c09087c70faa0fec0e9417d9bba033e19c822a80a728bc003810b023626ec11780cf034e019c6ee821327123f7402982250bde06c2067c9bb145e08bc003810b0236033c1ba8ddc819f084c9809388800f001c4dd83fb1de1001e08d8007019e05f447c4229839a4254566417d816a0a5414f817d01a2516a0bec29f052a1e34a108ece819f001c03289aa800f046c4dd8311019e4044114800702f908a606790b90196404451785cf048e08a46ee827505e208aa188c9bb145e062c02883110ef63774477822a862328bc204411b82360c444b3411b88220c4402889bb145e119c6ed83dd023638aa208ca2f0622062c23389bb045e3bc2114c21304523f5462e8460881340440e643fb945e0f720c4c5cf0bd20622028c05100a6228c9c4912080a317a47ea822700a20fb49c643f181aa50fc0d643d7885e0f5a1efc5bb123d0f1e1e3868f18250f361f38de4878f1a441d043ad812a501a0a9cc5902a6412c7ce43498692377c1c7cc2f1bc50d2662c8348871739dc62c8dc686a30d441f38c2f1c010d361a68ddc86bf134471543519bfe31647c6434d87ce3c0a174c55705d10d261f38f12868f173c1d44155888e227c4f590a28043160c010415387ce0f8c7cb413180ba03b426d8155002a054c0984343887a2b5219dc4a923ee0d24248432f98b23e7a158c2b11e390c0610682e3867a259a158cf2907f637aa155c3e71bd5093e62c8dea841b061c2e681a304b2180c90281e5137615542ab91db077a241c127820d1d463c3c0df8dea849f09641578241041b08345f142419e3a30bc79841a383ca061c2e682430482068c12c826f049e3c441f38de123d63354246913327e63a3c34d83ed055e40fa12cd20b0a5a04ba127c1870b9a07944dd811f823e2fea0d9c123036509060c39205035207942e682430b42168c2b087430eaa0ec412084e1065e037c90283b10c1a1e044dd85cd0b7e09bc127871904b2050c0de82a18246029212cc9bb17c6104c12c82a11831096653d811f06ce3c42127ca3d1a4e2722120d205076218342e690d3025a1c5c296826e83cb061c2e685830a5e06740f2824f03ce0244120860d01da434c86a826e846708cc7be83e71bf1093e0c385cd0b0606742d185a10ac2079429781e7188a015c0b292d5049e0964137c411081109667a1897719721d2c23b424f86d216a42d38421047e) (ReplayFast.packedGroup 6 0xf7c44f80a100ae0fca0bec48f036e2de44b341478f0201e405f80e90d5e005c05c815f0e3202b405f805d0f0201e407481ed02a205e4357801701fa302426f849118ee14840029055036e051c74b81830865051e61783e71bc63a6c050937302fa094a07ec227028e113422480fd08ba3bdc6178ef2828f3f6c2468164815b1abc0af801702f21c6405f81ed01d21e0403c91f7043640dc323916510f602b410481cf03ca14a428d808f137616f435286bf071603f417e88cf028e24a20afc8010d7a057c010416580ba0f220afc165036202fc07486af0f0201e400b879502be4ac409683bf0a9a2b0443b8611201a0c3c6648b6e82cb06c40a6917515d611ba0afc0f30791040602b83bf0016027c05c918a817f040417d80bf04dd04060af80bfa48e21ec1b040b187da105a056c11b22f5027629086bf0d4a1ab2049d18104be04b2009c1a701a1002e0058097015a02740b4810103e6081404982fb002602a2056c169012e09ba04ec33505f5002e242809d035605a402581f30126002ca1c80a4813b07cc0b48093001f00cc02b84ad0139002e005800f0139022e14d80bf1c8502066ef8ee505063b4202dc193052a09fc6f84013890a19940b4801303620c241bd869b01020b04115841903d2079c2d481790e2e05942af81910416016c05893df0a06114c18240818cca0c2434d852f040a012c0d5828519aa022c0408091002a02b4052430982d207cc1e3830900ae4fcc04992d4861319940d88013078e4314321863f0c8205a48a5874b08321c5c4d48233064e082c09a81cc85f719940d842b9882614e2000c2bb00020af2025c16908320bec102804b057205a4242826e821310bc234404b82d21064184831106261914185820500964be41f2404b862605a420c820506160c2462281f30126453408483e5080208fc3778151000a195c025896686270c240b482050212081420a8bfa86170c240b4841906160c4638c8801233e025c0d8430b840a1b041848169188a0424137808d012e431494288bd082a2b42184c309040a223c08d8dc308f10c260b4841902de0bee38c863d10020dc2056c0d9015a3ee2178c1c30125061e19d818685b30d1c0c340c18182061a16bc3af030d0b4e199818685a310d40c3423b8476061a160c463030d0ace3bd818684bb09740c3407380e6061a0cbc197030d049e0938186855b0c6c0c3421b8436061a152d2bf030d0a7e3af8186852f0e040c34289988e061a13cc2d9030d09d616b818684d71f040c340b7816e061a134c76d030d045608a818684cf21cc0c34263a5b2061a12bcc81030d09568358186849b31440c342478ef2061a11ace13030d08be5b08186845b18140c3422ba4ee061a114d237030d0896927818684474a6c0c3420fa516061a105d0d3030d08268908186840b45dc0c342038e7a061a0f9c5e3030d07b6300818683cb15ec0c341cf8b0e061a0e4c585030d071e2c08186838717940c341a78b9a061a0bcc78b030d059e2f3818682af17a40c341518f22061a0a6c78f030d050630581868273181c0c340e98c06061a049c1870126021404881392302199430680130612050494d87170d36434c34f80ed01d105060d38139830e024c3e0825904dd045e0ab822281eb0e6c17d40cf87c63e72059cef90e063bda053d0610299026e04d83e7185e386a04dcf9918b2383a031c797183101660c38ef91e561c3c78a814300b23c841848511232a2fe202ccf1502863cac0e284b1185d014e1b58052808316f428f8040808f061c03c87811c2500a61ee824c8023061c2e7842508c2061c0088059084a0b1c01484470fee03d2014c04700b240140144011830e011c945814522ea13340088059214200a420183fd19120eec0678cf080b3018c0144011830e10942e784610052018c0c380f5030e011c01491752516051421281f1001a0044a08813902b604dc33980590b02026a02cc2c704f2111c3cf8117052e0c4c35a8d12808f061c014826700b2314402385b1037d011e0c380a7005209a413385372516051421284cd0b9e011c23081870bc6407c0f64047830e029c02c802904d214dc9458145084a15ec02386c1080a2e240bc8c9e814f061c7d981870052016405384cd04ce4a2c0a281af04d210942e78b890166034682e8186816702cc023c26b25761b6415680470da61c6a059c50706e61cbc9208140814f061c62883b28137061c945814502ce26ea02cc187005209ac13482670a6e45d49458145084a0b1c26681f104c6016406881cf013616cc2da840b064202cc282813f0a0e1d84053409b830e13348ba8059039e00a4133826b04d214dc04d85b1030e01648ba83b08137061c945814504c610942e793f9030e029c2f185610b02026c0d882bd04360d42068c1872516051401482690a6e109416383f7080635a40b840a79812029c0b14059830e10942e78461030e07c4212885f089e179c3b2802904d2099c16387f7224a2e24104904c8053061c9458145137607940e38059005206f457093b5045a1652014c18700521e040f280d12516051426685cf0c1206ba014c1872516051406881e5038e133401481c90386407c0d7924f0f6d00a60c3805925160514068917504c607940e38425058e07cc0a893b5038200a44fc804b11f100a60c384cd01a24a2c0a28029203d)) (q (ReplayFast.packedGroup 6 0x1ae035897e824b146c0d38ea70b7901b6036806911f102fe0e781e5039209540128093017e0486096812b00ae354205fc4e101371c6c05640918d4a1afa03dc3eb02d2024c0e783eb04b2024403d816907d6026c057d187028e054a04dc3eb02d2024404d82a107d605a4048807b230e02b4168409b90020efa048c091017e0fac0e78169025a0a040578121013601748c384910cde02b46de412187d605a40e780bf012202bc140812d02364a8409081350c3642249da8adc815f0a0409680af02f2026c08d92a11361026e3ad809b113e245c1a1409182be02440b483eb02e20fac0ad412182361202048c3eb02ca1a7409083c7012206640c78125025e04b401b873082cb073c1f58259017e05a41f5816502e3076c21c416582d20fac097812d113e017448b82bb092219bc1de861910020a6c004415f87d605a4049415b825a02bc2708147804a1c6a05fc3eb02d2073c0a38c2f0126227c1c6918709221c6c0ec86230c3619dc05f84cf06ce3dac4d98fa0828f0fac0e78169004a0e841b3814700f62fe40a9d181230e1c7a0a3c3eb004a05a4096809300ba12441e788008277090c0a04135a0de0762089cf810e22045a072c05710ee461a026c56307d607240e3804d01ca025425d811303b21b0c4dd806515c22e641e98135183a04ec54580a30f0230646048bfb259a060c0a581d1114d04ee0a68362826b2b845f1835304c9044e07284bb012a071c1f58c130e421c6c3c0817902a21b0c5cc802918122f8c60c840f0c59039607281350226304a09ac0e5009a1c2c6094113825a138415440e5895201341f580e5099e0cd40148f0281cb16bc09640cf80523772060c3d11731013677c81c907d603940bb824303a60fac0e480e502ee12c4097812d19fa07b43db8bd50276090c067804d0f2a1d942de84dd0182071c01a8a2b1e1210dc37f8396819f0fac0e48177096204b4087815109c21c6c34980ce81cb030425881c4819f00a4784404d83920fac4dd81c7183a304c54581c5025a04bc67e80e903da00d484e8c090306336475b80410dfe13747644009879a04d40048da51b1219041bd40099e2a070c004813519fa013406781970f42412c1f1815305d204c2067ccfd094a062c0d385bd07c6146c7ce404da06a002409a84db09b2033c44f84a50316044c1f18f9d0a5247dc7ac8e691f423dac7d18e8b009a3f4c1ed40cf89b6002409a848d019e22cc0f291f70262412c74581b91d85033e067800b206a398401c82ff112a24341f180e4801304d47068e190c8211ec23f81a7001222740f280d0826b3164706813507c2385209ac1350aae47dc1758130826b19d444f8df1188633f481a91f7094a37b40898dcb034e14a428d81c309be38842de8dc507b613643f682931c3d04c64dd811f839e05a42524101805a422c0b890dc8173015c01980b881fb07b412a405f97ca36b453b400b8386002c1178258801709bc17d826f08321c5c04980d12892017c4dd800b0269017e009811f08321c6407e805f1e2103f613a84190e2e015c33286ad037e08549f040f38cc206c2071c06518b20c52066c02906a102fe2678c2f1f0102b617d80ac817346140c340ad804a107a04ec11b1cc1021617689ba80eb059424684df00e314042c8404b854e1644280829d251d0096001815e803b33bc3a0802f0892067c3414003803a1abc00b8003017e03a43c0807921a2155c030802522f631f400684df1f4d009605f80e9000601844598521003a155c2c886732266434435780170e2a05e43c08079004a01c403a838501e6438400a8137027e0e2426f80e3193201246648b688093018c0024025817e03a400180611166148400e85570b22012c33991330e2a05e438c8151004a0122025c85b02b620ea024c04901360fcc9da8342804b22cc3398521288a26ec0258449033e4cec0428069004a1ba42338dda810b0214012c025014102169da86e911f1012e2ab8591116619cc290806121a22f2c1f8868d214222dc047813f28ca14f49da8cc901c6414c475401d8d5e005c38c8003017e03a43c080790096073c0ed889f21a20aec9da907909be04b44704003817e07b4074878100f2057c0a8871902f202b400189bb003a021402581cf013a1abc00b889f077e0ad4290823f01fa02a204ec89f14b24dea042c15f000626ec025801d0e32077c44f802b05764ed447c808f01aa00d4845823a803b02fc00189bb039e057c02586af002e05e40a881ed01d21e0403c889f02fe01c41c684910a4207ac337820f00ea0214097812d0402033417c82f70262526c00e4085841e077404283bd08a6007421083908007051c0af81510f0202fc0748715015a000c0f286af002e158c03c8551097e130c24780b9091a2ac4095812d020202d41b2809d041e4aec42a8143101e07f451d409d825a0194095802d07ca036c04e85d30c922f8c4078f191da22a2c5cc8bfb085e0dfc0ea40038f0201e405f80e902be1c640bc8715015a06dc0a3859102161abc00b86ef113e01c407983bf00ae459c329852105aa01d40be84df0256332417b84c5117a000c1cc819104c23ba46178ee483231fec3fe9033102a08dc1ac8ef282fb0014280801506ca00c445e83bd068503ce3578017025a03cc26f81650a0208042904147836e057c38a8719028e05f444f8cc90652) (ReplayFast.packedGroup 6 0x13c16e8470805700ac08e41158056045408ec2fb0481045612082d10e263c742678f3681e3122c5dc402b818200ac07182250a59038e08a800a8057030401584750181034e10c8ea28183093c0698e1d01820aac70840d381a603041f38f1c81a70f9c0698021024a26ec8fb80e281a70ac406080d307c20f8c70e40d3856203041978e168183412c112818a807b1e0412a80d3007a05c43c080a31376030499f83ad012a1a4c324871f01e20bdc84d40d3807a26ec3c080a300ee2fec0b3813b14763024a398a8b05922f8a060c0d315c100f63c080a317c61e044dd8165038e00f40608301054900f63c080a329222f8a019c033007a2f2c0de40b38e1602ca018c6a30061045601090a4821301240bc811481d709540b840d387aa2f8a067c27d019e030e033896681632fe451b880b17c1027e5fd87d31475025e04b8eb50dee3ae204bc6ff0e1e3b12046c27d0339020e08b8e9480bf2f3c50f8d4b0fb22f647e0805e80f723645f1406d8f2a01dc1464063878a3812030c02100d900fe10e89131d9a0a8c694400f801e12b4019802f013d00ee252816e80631914214402f818600861f581cf00420004825803f006100861f5803f039e05a42528348802700bc0098145007e00840f18143012e00ec0158781000201840318be109de2512031c06312c22a140848a3680c70d4c27788e3119e092c15c4061802605140008a47158e2b744ef83d711f1014e1cf839d1d2100fe1f58021805e008201dc013000200ac87c8794805700ac017c07b05e100ae000802b0831004e009802e80430004010403185f60d22009c07b002500be000801300570fac010401380760bc44b3802b0386004a015c15300760bc4051814d005650fc06c8215083a45d43e192b70eb600fc3ef900d07462eea009c15300760bc4051802b00260234018802f004a0bfc0f1826d02a6028c6048063087e4adc1f789ea8027054c0518c090002004c01291c100a6018c95b83ef1c52055408e405382a600ec178802b04d9004e0308012803f107405884648027004c069801f0076025c0a980a318120004041922d0d7a018c90286c11c52014c7238e4b085638fa029c21f053635fc0294063829a054c3ad803f00c5020e01d809702a6028c604814d000210748ba92b707861d6c031401f81a600ec04b80830146054c178802b000209b420e917523824adc232827307860c4420083f702ba3c8c0eb801e81a700ec0a982f1014630240a6802b0646034c01f806304da107444488ba80c7018c72240d382a600ec051814d0646186c04b843f0d92068c0758a4320e901860a9803b04d6148a01dc03b0386018495b92051b5207a40f3898907ea00f409b8199002a0e0c0bd40618076054c0f481e7007a04dc030859d036900ee01d816e80a70d54597403b82a6000409384ab068a014c3ad832303d2079c1da829916ba481401d4053824e079c03081c304d607a409b84190186014c95b9205083a034c23c405382a606d48088052824f199400081b08187049c005408b818603441218013036e42cc124835f0115030e0618485002642cc74a8c090ace060c1c38a7a8187070400581b700ae445c859408b838211d47814053824e00ac04583d90886119420e80d900a608c4047405382a2091c029408b81160fac3e184b303d204dc03081b48117049c015806101161f0c0da943f02d5022e806812700560fac0a883d92776110c23287bd083a259c35e811d0186023c04b808a8023174c00840718a0a01c20b8c591001505963c08418818b03141ea8cc2818b2b4c57280c515ad057e06d89412079056e2ab8590826304bc15e8129905601340ad4029896e000401494a481e30f3c0944049844605e436d87728007197c3a68a7e8003057c001817102ca03c40008a3b0f02012421783eb017a0c643ec8fc11af647f406f813116e100060b280f1147600040b28049085e4c6a024c0491515000600183eb02fe025c349800102dd05fe213816482fb10bc6ae404980060b5c0a993bd009205c60a98c0882cb259c093800280931d6c024415f80060b4c5f1415ba40e05ba098c6df045900b645888d111ca2f8c2e586588007000c00582e28007054c016800300ae04bc01581b70261035644a896680070354016815b000602920adc153230e227438f411f82a21c7a06ac153039e00b40db8523025e00ac098402d805a054c049889d00560352016c02d02a6047c1a48057015d00b60a9800b0056002c06a8491113a186c888816f042a00b411d4153890a05a4005834112cd051e0bc90be826304c41a4889d04be0d240e180d5014a0094389827909c503ee2b380fa826b13ec0a48d4b0b92325a092ce1118b23e6a08bc1851766060453e4113822e1c343838112817f18f40a888010d2d01b6004859080d723e41ea8944801302fc0e781c900d6073c0e480bf014200246ef806d04aa0544092406d8392073c05f80a10012070c6ef80cf1ace01b4092c69d071d01b60e781c9017e02840048ddf071e00240e480bf03ca069c0a0889d0e320354052406b80da01ac4604009839202fc0e789bb00da073c0e480bf0142309405f851b0a5609540f681c90f0201e40a381250392095405f81cf014204d4001800909a636e20a3c1a703e2419c42d85bd00724f32092c039024904d60e480bf0041))) (q (q (ReplayFast.packedGroup 6 0x333437f92108063008c0e180050006007c225905f0c82190c007812d01f226940d092110102133c02d4027800a000c007812d01f2007c4d28023005e070c00e81af0896417c321859515c1007e011800f025a03e409780050006012c3b2800b0386080c634801d005e0f1c00f81af179642840d6813f02be112c0fa813d1932010c36082cb0219007e00580230d160f1c007812f025a0014001804b0386080c01780270896007c09c81e10b5205dc10884e106d219b41e540278016008c007812f004e00d425781e0804f003c09680f9001631a4011868b04f604bc076804b005e070c10180db095e078495281768047003c011812d01da04bc025802710fa091406d40278016070c10181308047003c09680f901da04bc0028003029a012c3b2802f1376002c0e1820318d200744d28031035e2f2c85081ad02be112c0fa813d00864ed41108023004e481c4828c2080630014001800f029a012c01789bb006204b407c89a5005e26ec00581c304064ed433d8220801f0014001814d005e26ec0058095001e014c028844b00610146029800500060144005809501f203b403f800f029a001401789bb001631a4088803080a701440058095024612e40d080a480a3003c0058095000a000c0a6802f1376004c375877520ee0ef42598031803a00bc17080831de21c3c783400f801602540028003005e31a400e81af035a112c1b7800f00261bac3ba90770771008e01789bb15ba02cc02c8e78801f002c04a80050006007401781af0896070c18e812318d206b40fa836f214202240a6804b1376080c00784b3014a1af410381a5117a0882002c4850015000e01789bb0016070c1018003005604ec096812f01da028c03b800500a2008c10880db070a034a011c00b0386080c015813b025e04b4076803101f2074c2d4823504f2106401789bb003a21f4039804d01a60be43428023035d00c600582b7006e00c409440518006106400fc4af0015001600580030056106409680f9003a04bc051800500ee02d40e1813b005e26ec1018add148e0bd400d80c5158d0016005827d120e12bc03640038f2a00bc00e8003035e00145ae86bc800b002c0e18203003a00bc00181af240a012c0268271003a00bc0d79205001601340028095038604e42d38c69035a07d421f813d04062b8419b92072376029420e91f8800b12cc0054003809600bc00581c30406000c029804d02ee0b3a001c00b00a2025401789bb003a1af44009243034245d43ab8aeb0026048c00f92050006001404b814e803f002c04a801e80a3012c00581c3040600bc0968c1300ae1af4270830f095e02fc0f0805102ed015e0278053a40a0d3a027c00b0386080c0178177009a0782025c00b18d2070c121820f052e0ea435e804c808f045c058401d983a0072021c68522d100f600584af079d00c682980da803b00bc80881570016042c4d58ab128ea03dc2429473009e025425984ad1b6a007401884b10f2a39c4377825b108e401c1458f0710923c0a018c2e10f8606ba00ccad10296052455b82d913bd005e021871a802704b400584b10415002e0058017002600ac03e878101d201e401e836503ea039400c8093015e02b200cc01300561e0403c8017007a0d940fa802f001601c401280e9006216f42608075025603948b3808703ca155c02380db015a1c6c1578cd5270a314c3a78407003200146648053168d0066017800b03ca011c009802b0f0201e400b803d06ca07d4012807d0aae021c07480750256036c07280ad0e363354025817706ee0abc377827d021633247848ef100323b3a023c01300561e0403c8017007a0d940fa802f001601c401280e9006216f426080e522ce01f41d486c1015a10149c2871a807b004c015878100f2002c074803103ee03b426180e509c5004e005802f002607c41218047025e04b405580cb00ba01d400a4013807a04b4270801303a6009404d4013825a00f4270800b005e069c074859102b6028c00983cf0aaa1bd403b403d825a011c005805703f603a401e4057812604b402e800b03ca04bc0178d590422021201ec02f0016433c02b8013007a0d3200cc63505be0d6499c8238802f011c00580170d3a0184018802f0cca04848f4805d09c218f407684db0e3a03a443081fb002a00641ae80350109005e0058065002e03a40238061005e04842a6835d09bd01961a480578016015c004825880af015c05c800a80af002c12c81e5206a027444f82b68063002c01781f301fa05c2015c02f009e09540158017031200c401e8f03099e3c22018c01701821064017802b007a1c4c018822506f209e46a28123294900c602780e2802f00bc4dd806501821c8438f80310c8a1abc00b80a3009e106402b91870dbe19ac27082250e7207bc0a386c101ca08341f2812b08a60bcc063802680cb0194017804f018203ac38f40658832459c060804f0e3e01f408791870a9a08942a0866b0e42028c2b1802f005600f403280f3225e4aec03d809e81e728ec5cc8af9055903ae27081208183304c017804f005600f407a802f007a03cc1d5404f89621062015c4190962004c017855701d5004e0608013137600ac0608ea30832015c88c8f0f03763a02015c0c11d46042c005811509c2048c01586ef0e3e1c743328cd50c7a47a413e82af1e023cec7778e391dbe) (ReplayFast.packedGroup 6 0x2c004813320250026001800700160b1c13380011376004c00480ff020a003c00a801100321c6436580268033001c00986df092d004600382430021003e0018007020a03fc005828704ce407400089bb00261b7c38f886301d2009435a81c7001e00440048007000200640b68421004d00666048007049a000400e828e801f000c00382c7000226ec00494110a7e02649b6810104ba007a005c003000e1b7c00c811f0002006c06c89bb00162b844488cbf011e003ca52400b8006004c00089bb000e1b7c00c811f0016006c06c801f020a0024a33853f07260f9438d401f8006000400480270052028200dc003000e002c08280ff020e1b7c00c811f0002004c00d93cf041214fc91f810f0e36000c00089bb07ba002401281c7023222441288c088037000c12181f1000e002c07f81070dbe006408f80011376004c109909528b241f400d80030e8e0a440c6855a8017001c36f801303860004a24801f0016050200fc00309620282005c003000e004c808800100121b7c17781c309c6130c00c811f1376007c83e80d901ae002c05b801b819a006c183401f8006001c80886df2892006408f801f04520b341f6832a803f000c3c0800113762254007802c80330064009401b838e2f2a00ac0032191004e00180011376004c003801b0832218c0128489090a0054a08853f02c242ca00dc0030386000400d81bf26c6000c000822f04920d8200dc4190e3244340524015800e1b7c0e180010e3605bc4dd822f0066223a009d011000f000c4b38335000226ec57080670336001a006c0bd1475001e00180130f02106400680070002376c17184b726c60c0a009c3350046004c5b8945117c5004e00680071475003e001806a801b004c00a800d0db6007c00d800f0dda05448f4864308d5003e00d80090026003c01582c5069100ae001800d09c2241c00d81c7002a004c00f81510e424aec36d8287083a00044dd800f0046225461482f3124a16dc14740238006259a00fc0130002003c4dd801b0012008c0138421001a005400f40278006033c110401f804e09dc23980030db61bb49c1801e804f00041774023802605cc064824310b6006c004800100460bbc2e940238006003c00088f3003f16ec4b3401b801a003c20c8717120e11ca006c0030002003c0e180170036121406882030416090c631946502ea003200ec00305c21d6c0d7806300ce058a00dcae1001e006448393b4803312bc00bc00305c5005600781c3090e19942468061045e00ea009c0130dae0cc2009c01302a2098c00a811f18621c7200ac003001e004c0ca80d909c20352009c003001e070c00a8019002e009438c8715002605bc32380910906318c2714013800600044dd81cd001e03a400981c71812006c22d895711c633ac08188ce8037000c0e180b7084641c41ca40178006003c0e68015003200044dd87810386006c0748a5b280603648f282770026174c26188cb0e2e16ec9da80168037000c00089bb039a003c00d801f003a116c6ed8ef5039600b200ec0011376478400e81590d1a0e9c0458f70803f000c1ee811912cd00768f084850f4208ca00dc003037e036200cc1c3001208ba00bc00311f1005600181cd001e043c06c845b116238a2009c00307ba37d40618ae0801f000c00080a10962000c00080a108ea12249c4841926ea082c38a80a4801b1a340f0400b80061d1c01c862e800b2eec5b88caf1731000e00180050f02002a002c003000a002e0158419007a04b2002c0050386000c00685a52582090c007800b0092080c634801d02a203a4545801302de02545f1802f137628ec209801707aa0054571401799f2302200ac02f13760b6c1ea805500321f640ff40138016000c0248151038600342d292c1003a03a4545801b000a090c2df802f1376080c38b801301be12cc09780b500be005449e8a3d133e3f04417948c802b04bc01789bb008a06cc186400d838604e400584af038604e401180030016095c007802f1376080c6348015001a02241c28201025e41bc00f8017006e00d438d8509057e0f942de803f19f60b940184023801603b43194015838604e400580150962007e26d812c802b002c63480150006070c09c92c1003e1c6c2588487025e008c06d83a9004e18740208277011a2b82020c1c30272002c2588203025e04a40018017074900c600186ef005e26ec005810b05ce19541ff8879104e096a013c1c30272002c25882030006121c0fa814102a200bc4dd87390b7a010409f8131060d008e0fa92bb0d6a1acc053401f8386000c0058c69002a050409c800f04061c5402682d92216007c06d80a4803f1c540fa81c3005e344c21085bd0dce4722007c0030236002c0e1820309061904323871b001e1384436400f8016000c08d81c30406120c320864710c6481c483937a8007070c0028003001e00ac096801f09c21df200fc00f005604b40028003003e200492184e10eba36f200fc01d0016070c101802f13760014025800f0832158c0518023003e12d4089402381e2011a00fc00f003e3cdc3889210803f1c1c3858f00801f0014001804b005e26ec00581c304060534007812f0046007c0d08027009e00c41708ab3042226a4243869680630014001804b001e008c00f81a1004e013c09680f9134a070c22583c120be1dd4320803115ba)) (q (ReplayFast.packedGroup 3 0x334c38d400d800a00440118a3b05660a7c598834b0175001600882690386008c20981f9000203bc00287811376050420c81a70ac6003446f87d91f82003c19e828918122fec09a88e901f6133c54585dd20220374599400f8386000c20980230f02050446f87db1062069c00089bb03f20044003821716e210b419f823d1c522e641248c98800b008c0038013183200141fe87671a2633b495d833f18ce2dc2002c5cb0862001c0088023001e00044dd8c37173232640028143063d004e0118c1908622cc41a5947880232eec007c00f090a005a007c3991812039c000810880171a4c003400980421642003c0070dbe) (q (ReplayFast.packedGroup 2 0x2a2002c1c3002200240d4800504d2008c00383690016050412b878100d228ec60c8a8b084649ec1148b71016a0cfc070806e8017090c51d400983860044134800d02fa30240028023000e28ec60c8bfb1516090c6d681830586050409c8fc117321e04004882f084602dc937800b1c7a08a40ac8b310d86) (ReplayFast.packedGroup 1 0x427780228003304c19a8be30386000401182030679000600089bb000a004400480030352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31349 : (runProg 6 (evenMask 217) (s31349,get4 s31349 0) p31349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h80 h88 h92 h99 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s31349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z5114,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,(R Z6833 u92 92),Z2467,Z2467⟩⟩,⟨⟨Z175,Z3820,Z175,Z175⟩,⟨Z991,(R (R Z5301 u62 62) u126 126),Z991,Z991⟩,⟨(R Z1762 u97 97),(R (R Z6112 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2652 u60 60),(R (R Z7201 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z343,Z4800,Z343,Z343⟩,⟨(R Z1145 u88 88),Z5442,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2851,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2851,Z2851⟩⟩,⟨⟨Z518,Z4953,Z518,Z518⟩,⟨Z1323,(R (R Z5605 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2273,Z6542,Z2273,Z2273⟩,⟨Z3264,(R Z7673 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,(R (R Z5146 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6875,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3880,Z192,Z192⟩,⟨Z1007,Z5329,Z1007,Z1007⟩,⟨(R u40 Z1835 40),Z6164,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2693 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4825,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1191,Z5488,Z1191,Z1191⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7469 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z551,(R (R Z4988 u60 60) u124 124),Z551,Z551⟩,⟨Z1376,Z5657,Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z6644,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z921,Z5193,Z921,Z921⟩,⟨(R u93 Z1581 93),Z6008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R Z6975 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4748 u60 60) u124 124),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u29 Z1050 29),Z5363,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6220,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7382,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z455,Z4853,Z455,Z455⟩,⟨Z1210,Z5522,Z1210,Z1210⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7489 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z574,Z5057,Z574,Z574⟩,⟨Z1412,Z5710,Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z6737 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3737,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z958 u17 17),(R (R Z5233 u62 62) u126 126),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1631 u16 16),(R Z6060 u92 92),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z4777,Z308,Z308⟩,⟨Z1111,(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),Z1111,Z1111⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z6294 u16 16) u80 80),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2827 103),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z497,(R (R Z4898 u60 60) u124 124),Z497,Z497⟩,⟨(R u29 Z1255 29),Z5568,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,(R Z6470 u88 88),Z2238,Z2238⟩,⟨Z3051,(R Z7576 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5086 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z5123,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2484 u80 80),Z6841,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z180,Z3825,Z180,Z180⟩,⟨Z995,Z5309,Z995,Z995⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z6124 u88 88),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2661,Z7277,Z2661,Z2661⟩⟩,⟨⟨Z347,Z4806,Z347,Z347⟩,⟨Z1152,(R (R Z5451 u60 60) u124 124),Z1152,Z1152⟩,⟨(R Z2133 u97 97),(R (R Z6342 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2855,(R (R (R Z7439 u16 16) u80 80) u92 92),Z2855,Z2855⟩⟩,⟨⟨Z531,Z4962,Z531,Z531⟩,⟨Z1352,(R (R Z5614 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2283,Z6552,Z2283,Z2283⟩,⟨Z3284,(R Z7679 u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R (R Z5175 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨Z2522,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1011,(R (R Z5337 u60 60) u124 124),Z1011,Z1011⟩,⟨(R u99 Z1846 99),Z6180,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2720 113),Z7314,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4835 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1197 u88 88),Z5495,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2176,Z6380,Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z5005,Z557,Z557⟩,⟨Z1383,Z5668,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6660,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z925,(R (R Z5206 u62 62) u126 126),Z925,Z925⟩,⟨(R u93 Z1591 93),Z6020,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z7017,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z4756,Z281,Z281⟩,⟨(R u93 Z1076 93),(R (R Z5371 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z6236 u16 16) u80 80),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2805,Z7388,Z2805,Z2805⟩⟩,⟨⟨Z472,Z4858,Z472,Z472⟩,⟨Z1214,(R (R Z5530 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2212,Z6432,Z2212,Z2212⟩,⟨(R Z3023 u60 60),(R (R Z7501 u88 88) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z581,(R (R Z5070 u60 60) u124 124),Z581,Z581⟩,⟨Z1418,Z5732,Z1418,Z1418⟩,⟨(R u45 Z2336 45),(R Z6752 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,⟨Z968,Z5247,Z968,Z968⟩,⟨(R (R Z1655 u80 80) u92 92),Z6078,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2612 113),Z7158,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z4784,Z328,Z328⟩,⟨Z1118,Z5420,Z1118,Z1118⟩,⟨(R u40 (R u38 Z2043 38) 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u103 Z2832 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z501,(R (R Z4902 u60 60) u124 124),Z501,Z501⟩,⟨(R u93 Z1281 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2247,(R Z6480 u88 88),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5090,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1477 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z722,Z5127,Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6847,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3850,Z184,Z184⟩,⟨Z999,Z5313,Z999,Z999⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6142,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2670,(R (R Z7294 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u40 Z357 40),Z4812,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1160,Z5458,Z1160,Z1160⟩,⟨Z2151,(R (R Z6348 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u40 Z2860 40),(R (R Z7446 u16 16) u80 80),(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z542,Z4967,Z542,Z542⟩,⟨(R Z1356 u92 92),Z5642,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2292 u124 124),Z6560,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3310,(R Z7718 u92 92),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R (R Z5180 u60 60) u124 124),Z898,Z898⟩,⟨(R u29 Z1557 29),(R Z5982 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4736,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,Z5342,Z1031,Z1031⟩,⟨(R u99 Z1853 99),(R Z6190 u92 92),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u38 Z2750 38),(R (R Z7332 u88 88) u92 92),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z406,Z4839,Z406,Z406⟩,⟨Z1202,(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),Z1202,Z1202⟩,⟨Z2180,Z6390,Z2180,Z2180⟩,⟨Z2946,(R (R Z7478 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z562,(R (R Z5010 u62 62) u126 126),Z562,Z562⟩,⟨Z1403,Z5692,Z1403,Z1403⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u81 81),Z5218,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1595 93),Z6038,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2574,(R (R Z7069 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z290,(R (R Z4766 u62 62) u126 126),Z290,Z290⟩,⟨(R u93 Z1088 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6252 u92 92),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2812 u39 39),(R (R Z7401 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z483,(R (R Z4865 u60 60) u124 124),Z483,Z483⟩,⟨Z1218,Z5536,Z1218,Z1218⟩,⟨(R u99 Z2220 99),Z6440,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3042,(R Z7508 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z589,Z5074,Z589,Z589⟩,⟨Z1425,(R (R Z5736 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2362 109),(R Z6767 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3430⟩⟩,⟨⟨⟨Z163,Z3764,Z163,Z163⟩,⟨Z980,Z5257,Z980,Z980⟩,⟨Z1712,Z6088,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z4788,Z332,Z332⟩,⟨Z1128,(R (R Z5428 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u40 Z2048 40),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2841,(R (R (R (R Z7423 u16 16) u80 80) u88 88) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z505,(R (R Z4918 u60 60) u124 124),Z505,Z505⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2257,(R Z6496 u92 92),Z2257,Z2257⟩,⟨Z3235,(R (R Z7636 u88 88) u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5099 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6813,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z5137,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6869,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨Z1003,Z5322,Z1003,Z1003⟩,⟨(R u40 Z1831 40),Z6152,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2677,(R (R Z7300 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z365,Z4819,Z365,Z365⟩,⟨Z1169,Z5469,Z1169,Z1169⟩,⟨Z2159,(R Z6356 u88 88),Z2159,Z2159⟩,⟨Z2877,(R (R Z7450 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z546,(R (R Z4977 u62 62) u126 126),Z546,Z546⟩,⟨Z1360,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2304 45),Z6632,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3314 u126 126),Z7757,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z905 u17 17),Z5189,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1567 29),Z5990,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4740,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1039 u92 92),Z5352,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1860,Z6206,Z1860,Z1860⟩,⟨(R Z2782 u126 126),(R Z7339 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4847 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1206,(R (R Z5518 u60 60) u124 124),Z1206,Z1206⟩,⟨Z2185,(R Z6402 u88 88),Z2185,Z2185⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z567,(R (R Z5051 u60 60) u124 124),Z567,Z567⟩,⟨(R Z1408 u92 92),(R (R Z5702 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3726,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u81 81),Z5224,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1627 u16 16),Z6048,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2579 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4770,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1098,Z5407,Z1098,Z1098⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6276,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2820,(R (R Z7407 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z491,Z4888,Z491,Z491⟩,⟨Z1224,Z5544,Z1224,Z1224⟩,⟨Z2225,(R (R Z6452 u88 88) u92 92),Z2225,Z2225⟩,⟨(R Z3047 u124 124),Z7552,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z595,Z5078,Z595,Z595⟩,⟨(R Z1438 u60 60),(R (R Z5740 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2385 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3451⟩⟩,⟨⟨⟨Z167,Z3795,Z167,Z167⟩,⟨(R Z986 u81 81),(R (R Z5266 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1753,Z6098,Z1753,Z1753⟩,⟨Z2647,(R (R Z7197 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4796 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1141,Z5433,Z1141,Z1141⟩,⟨Z2083,(R (R Z6326 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2847,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z509,Z4940,Z509,Z509⟩,⟨Z1309,Z5597,Z1309,Z1309⟩,⟨(R Z2267 u60 60),(R Z6516 u92 92),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3258,(R (R Z7641 u88 88) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R u93 Z1490 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u40 Z2440 40),(R Z6822 u88 88),(R u40 Z2440 40),(R u40 Z2440 40)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z696,Z5115,Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R Z6834 u92 92),Z2473,Z2473⟩⟩,⟨⟨Z176,Z3821,Z176,Z176⟩,⟨Z992,Z5302,Z992,Z992⟩,⟨(R (R Z1763 u97 97) u102 102),Z6114,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2653 u60 60),(R (R Z7227 u88 88) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4801,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1146,Z5443,Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2852 40),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z519,Z4956,Z519,Z519⟩,⟨Z1327,(R (R Z5606 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2275,Z6544,Z2275,Z2275⟩,⟨Z3272,(R Z7674 u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z5151,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3881,Z193,Z193⟩,⟨Z1008,Z5330,Z1008,Z1008⟩,⟨(R u40 Z1836 40),Z6170,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2708 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4827,Z380,Z380⟩,⟨Z1193,Z5490,Z1193,Z1193⟩,⟨Z2171,Z6374,Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4991,Z554,Z554⟩,⟨Z1380,Z5659,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6648,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z7834,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z922,Z5194,Z922,Z922⟩,⟨(R u93 Z1582 93),Z6012,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R Z6977 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4751,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u29 Z1051 29),Z5368,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6224,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,Z7383,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4855,Z459,Z459⟩,⟨Z1211,Z5525,Z1211,Z1211⟩,⟨Z2199,Z6424,Z2199,Z2199⟩,⟨Z2999,(R Z7490 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z575,Z5060,Z575,Z575⟩,⟨Z1414,Z5711,Z1414,Z1414⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6742,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3739,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z959 u17 17),Z5234,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1632 u16 16),Z6062,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2603 113),(R Z7095 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,(R (R Z4781 u60 60) u124 124),Z314,Z314⟩,⟨Z1114,(R (R Z5416 u60 60) u124 124),Z1114,Z1114⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6296 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2829 103),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z498,(R (R Z4899 u62 62) u126 126),Z498,Z498⟩,⟨(R u29 Z1260 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2242,(R Z6472 u88 88),Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7577 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5087,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u29 Z1472 29),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2409 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R (R Z5124 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6842,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z181,Z3830,Z181,Z181⟩,⟨Z996,(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),Z996,Z996⟩,⟨(R u99 Z1799 99),(R Z6128 u92 92),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2664,Z7278,Z2664,Z2664⟩⟩,⟨⟨Z353,Z4809,Z353,Z353⟩,⟨Z1154,(R (R Z5452 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2136,(R (R Z6343 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u40 Z2856 40),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z536,(R (R Z4963 u60 60) u124 124),Z536,Z536⟩,⟨Z1353,(R (R Z5635 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2286,Z6554,Z2286,Z2286⟩,⟨Z3298,(R Z7681 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,(R (R Z5176 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1554 29),Z5976,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,(R (R Z5338 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u99 Z1847 99),Z6182,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2726 113),Z7316,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4836 u62 62) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1198 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,Z6384,Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z5006,Z559,Z559⟩,⟨Z1400,(R (R Z5669 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6664,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z5208,Z926,Z926⟩,⟨(R u93 Z1592 93),Z6026,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),Z7028,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z284,Z4758,Z284,Z284⟩,⟨(R u93 Z1077 93),Z5376,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1931 38),Z6238,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2808 u39 39),(R (R Z7398 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z475,Z4861,Z475,Z475⟩,⟨Z1215,Z5531,Z1215,Z1215⟩,⟨(R Z2214 u35 35),Z6434,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3037,(R Z7505 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z585,(R (R Z5071 u62 62) u126 126),Z585,Z585⟩,⟨Z1419,Z5733,Z1419,Z1419⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6759,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3412⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z969,Z5254,Z969,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),Z6080,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7173 u16 16) u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z329,Z4785,Z329,Z329⟩,⟨Z1119,Z5421,Z1119,Z1119⟩,⟨(R u40 (R u38 Z2044 38) 40),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u103 Z2833 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z502,(R (R Z4903 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1286 93),Z5576,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2249,(R Z6484 u88 88),Z2249,Z2249⟩,⟨Z3211,Z7618,Z3211,Z3211⟩⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R u29 Z1483 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6792 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z741,Z5131,Z741,Z741⟩,⟨(R u29 Z1503 29),(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,⟨Z1000,Z5314,Z1000,Z1000⟩,⟨Z1818,Z6144,Z1818,Z1818⟩,⟨Z2673,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z359,Z4814,Z359,Z359⟩,⟨Z1164,Z5460,Z1164,Z1164⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨Z2867,(R (R Z7447 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z543,Z4968,Z543,Z543⟩,⟨(R Z1357 u92 92),(R (R Z5647 u60 60) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2293 u124 124),Z6562,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7722 u92 92),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z900,(R (R Z5181 u62 62) u126 126),Z900,Z900⟩,⟨(R u29 Z1564 29),(R Z5984 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z4737,Z244,Z244⟩,⟨(R (R Z1036 u88 88) u92 92),Z5345,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u99 Z1854 99),(R Z6192 u92 92),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2764,(R Z7336 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,(R (R Z5507 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2182,Z6392,Z2182,Z2182⟩,⟨(R Z2970 u60 60),(R (R Z7479 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z563,(R (R Z5018 u60 60) u124 124),Z563,Z563⟩,⟨Z1404,Z5694,Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u81 81),(R (R Z5219 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1604,(R (R Z6042 u16 16) u80 80),Z1604,Z1604⟩,⟨Z2575,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z294,Z4767,Z294,Z294⟩,⟨(R Z1091 u81 81),(R (R Z5401 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6254,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2817,(R (R Z7404 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z486,Z4867,Z486,Z486⟩,⟨Z1219,Z5538,Z1219,Z1219⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,⟨Z3043,(R Z7516 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R Z590 u16 16),Z5075,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1427,Z5737,Z1427,Z1427⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6768 u92 92),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3433⟩⟩,⟨⟨⟨Z164,Z3773,Z164,Z164⟩,⟨(R Z983 u81 81),Z5262,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u38 Z1723 38),Z6090,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7192 u16 16) u80 80),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4789,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1131,(R (R Z5429 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u40 Z2049 40),(R (R Z6310 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2843 40),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z506,(R (R Z4934 u60 60) u124 124),Z506,Z506⟩,⟨(R u93 Z1299 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2260,(R Z6506 u92 92),Z2260,Z2260⟩,⟨Z3237,(R (R Z7637 u88 88) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5100 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6817,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z5141,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z5879,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6872,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,⟨Z1004,Z5323,Z1004,Z1004⟩,⟨Z1832,Z6156,Z1832,Z1832⟩,⟨(R Z2678 u124 124),(R (R Z7301 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u40 Z366 40),Z4822,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1172,(R (R Z5470 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2164,(R Z6358 u92 92),Z2164,Z2164⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7451 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z547,Z4979,Z547,Z547⟩,⟨Z1368,(R (R Z5651 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6636,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7758,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z906 u17 17),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1568 29),Z5992,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R Z6947 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z4741,Z261,Z261⟩,⟨(R (R Z1040 u88 88) u92 92),Z5353,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1864,Z6212,Z1864,Z1864⟩,⟨(R Z2783 u102 102),(R Z7341 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4848,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1207,(R (R Z5519 u62 62) u126 126),Z1207,Z1207⟩,⟨Z2186,(R Z6404 u88 88),Z2186,Z2186⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7485 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z568,(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),Z568,Z568⟩,⟨(R Z1409 u92 92),(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z5225,Z936,Z936⟩,⟨Z1628,Z6050,Z1628,Z1628⟩,⟨(R u49 Z2586 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4772,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1106,(R (R Z5409 u60 60) u124 124),Z1106,Z1106⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6278,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2821 103),(R (R Z7408 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z492,Z4890,Z492,Z492⟩,⟨Z1226,Z5547,Z1226,Z1226⟩,⟨(R u99 Z2229 99),(R Z6454 u88 88),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3048 u124 124),Z7553,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z600,Z5081,Z600,Z600⟩,⟨(R Z1439 u60 60),(R (R Z5741 u62 62) u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2386 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3452⟩⟩,⟨⟨⟨Z172,Z3799,Z172,Z172⟩,⟨(R Z988 u81 81),(R (R Z5295 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6106,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2649 u60 60),(R (R Z7198 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z340,(R (R Z4797 u62 62) u126 126),Z340,Z340⟩,⟨(R Z1142 u88 88),Z5439,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2848 40),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z510,Z4941,Z510,Z510⟩,⟨Z1310,Z5602,Z1310,Z1310⟩,⟨Z2269,(R Z6518 u92 92),Z2269,Z2269⟩,⟨Z3260,(R (R Z7642 u88 88) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z692 u16 16),Z5111,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u40 Z2443 40),(R Z6824 u88 88),(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z714,Z5117,Z714,Z714⟩,⟨(R u93 Z1496 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u104 104),(R Z6837 u92 92),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z178,Z3822,Z178,Z178⟩,⟨Z993,(R (R Z5307 u60 60) u124 124),Z993,Z993⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6120,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2654 u60 60),(R Z7231 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4802,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1147 u88 88),Z5447,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,(R (R (R Z7437 u16 16) u80 80) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z522,Z4959,Z522,Z522⟩,⟨Z1332,Z5610,Z1332,Z1332⟩,⟨Z2279,Z6546,Z2279,Z2279⟩,⟨Z3273,(R Z7675 u88 88),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),(R (R Z5154 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1009,Z5335,Z1009,Z1009⟩,⟨(R u40 Z1837 40),(R (R Z6174 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2713 113),Z7307,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4828,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R (R Z5491 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2174,Z6376,Z2174,Z2174⟩,⟨(R u49 Z2908 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z555,Z4992,Z555,Z555⟩,⟨Z1381,(R (R Z5660 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,Z7836,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,Z5197,Z923,Z923⟩,⟨(R u93 Z1583 93),Z6014,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z6980 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z275,Z4752,Z275,Z275⟩,⟨(R Z1065 u17 17),Z5369,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u109 Z1917 109),(R (R Z6234 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2796,Z7384,Z2796,Z2796⟩⟩,⟨⟨Z465,(R (R Z4856 u60 60) u124 124),Z465,Z465⟩,⟨Z1212,Z5526,Z1212,Z1212⟩,⟨(R Z2210 u35 35),Z6426,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3018,Z7495,Z3018,Z3018⟩⟩,⟨⟨Z579,Z5063,Z579,Z579⟩,⟨Z1415,(R (R Z5714 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2333 45),Z6743,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3390⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R Z960 u17 17),Z5243,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z6064,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7101,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z317,(R (R Z4782 u62 62) u126 126),Z317,Z317⟩,⟨Z1116,(R (R Z5417 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R Z6298 u16 16) u80 80),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u103 Z2830 103),(R (R Z7413 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z499,Z4900,Z499,Z499⟩,⟨(R u29 Z1261 29),Z5571,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2243,(R Z6476 u88 88),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7578 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z615 u92 92),Z5088,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1473 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R (R Z5125 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1500,(R (R Z5862 u62 62) u126 126),Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u104 104),Z6843,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z182,Z3847,Z182,Z182⟩,⟨Z997,(R (R Z5311 u60 60) u124 124),Z997,Z997⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6130,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2666,Z7282,Z2666,Z2666⟩⟩,⟨⟨Z354,(R (R Z4810 u60 60) u124 124),Z354,Z354⟩,⟨Z1155,Z5453,Z1155,Z1155⟩,⟨Z2138,(R (R Z6344 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u40 Z2857 40),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z539,(R (R Z4964 u62 62) u126 126),Z539,Z539⟩,⟨(R Z1354 u92 92),Z5639,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2289 u124 124),Z6556,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3299,(R Z7691 u92 92),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z5177,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5978,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4734,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1019,Z5340,Z1019,Z1019⟩,⟨(R u99 Z1848 99),Z6184,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2731,(R Z7320 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4837,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1199 u88 88),(R (R Z5497 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,Z5007,Z560,Z560⟩,⟨Z1401,Z5687,Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,Z5209,Z927,Z927⟩,⟨(R u93 Z1593 93),Z6030,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z7066,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z4764,Z285,Z285⟩,⟨(R u93 Z1082 93),Z5378,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6242,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2810 u39 39),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z476,Z4863,Z476,Z476⟩,⟨Z1216,Z5532,Z1216,Z1216⟩,⟨(R u99 Z2217 99),Z6436,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3038,(R Z7506 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z586 u16 16),Z5072,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,Z5734,Z1421,Z1421⟩,⟨(R u109 Z2356 109),Z6763,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3422⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨Z970,(R (R Z5255 u60 60) u124 124),Z970,Z970⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z6084,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2614 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4786,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1121,Z5426,Z1121,Z1121⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2835,(R (R Z7421 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z503,Z4911,Z503,Z503⟩,⟨(R u93 Z1287 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2253,(R Z6488 u88 88),Z2253,Z2253⟩,⟨Z3216,Z7622,Z3216,Z3216⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5092,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5778,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z6801,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3547,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z742,(R (R Z5135 u60 60) u124 124),Z742,Z742⟩,⟨(R u29 Z1505 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6864,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3855,Z186,Z186⟩,⟨Z1001,Z5316,Z1001,Z1001⟩,⟨(R u40 Z1829 40),Z6146,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2675 u124 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u40 Z360 40),Z4815,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1165,(R (R Z5461 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2156,Z6352,Z2156,Z2156⟩,⟨Z2868,(R (R Z7448 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z544,Z4969,Z544,Z544⟩,⟨Z1358,(R (R Z5648 u62 62) u126 126),Z1358,Z1358⟩,⟨(R Z2294 u124 124),Z6564,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7748,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z5182,Z901,Z901⟩,⟨(R u29 Z1565 29),(R Z5986 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z4738,Z247,Z247⟩,⟨(R (R Z1037 u88 88) u92 92),Z5347,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1858,Z6194,Z1858,Z1858⟩,⟨Z2773,(R Z7337 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z420 1),Z4845,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1204,(R (R Z5508 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2183,Z6394,Z2183,Z2183⟩,⟨Z2982,(R (R Z7481 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z564,(R (R Z5039 u60 60) u124 124),Z564,Z564⟩,⟨Z1406,(R (R Z5695 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z932 u81 81),(R (R Z5220 u62 62) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1606,(R (R Z6044 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4768,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1095,(R (R Z5405 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u38 Z1943 38),Z6256,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2818,(R (R Z7405 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z488,(R (R Z4886 u60 60) u124 124),Z488,Z488⟩,⟨Z1220,(R (R Z5539 u60 60) u124 124),Z1220,Z1220⟩,⟨(R u99 Z2223 99),Z6446,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3044,(R Z7517 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R Z591 u16 16),Z5076,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5738,Z1430,Z1430⟩,⟨Z2382,Z6778,Z2382,Z2382⟩,Z3434⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R Z984 u81 81),Z5264,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1736 u33 33),Z6092,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2628,(R (R Z7195 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z334,Z4792,Z334,Z334⟩,⟨Z1139,Z5431,Z1139,Z1139⟩,⟨(R u40 Z2050 40),(R (R Z6312 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2844,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z507,Z4938,Z507,Z507⟩,⟨(R Z1304 u81 81),Z5587,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2263 u60 60),(R Z6508 u92 92),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3242,(R (R Z7638 u88 88) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5101,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R (R Z6818 u88 88) u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z5142,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5907 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6873,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3868,Z190,Z190⟩,⟨Z1005,(R (R Z5324 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1833,Z6160,Z1833,Z1833⟩,⟨(R Z2679 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4823 u60 60) u124 124),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1186,(R (R Z5471 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2165,(R Z6360 u92 92),Z2165,Z2165⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7452 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z548,Z4980,Z548,Z548⟩,⟨Z1369,(R (R Z5652 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z6638,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z907 u17 17),(R (R Z5191 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1569 29),Z6004,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z6952,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4745,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5360 u60 60) u124 124),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1870 u104 104),Z6216,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7351 u92 92),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1208,Z5520,Z1208,Z1208⟩,⟨Z2187,Z6410,Z2187,Z2187⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7486 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z569,(R (R Z5055 u60 60) u124 124),Z569,Z569⟩,⟨(R Z1410 u92 92),(R (R Z5706 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2328 109),Z6735,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3733,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z941,Z5231,Z941,Z941⟩,⟨(R Z1629 u16 16),(R Z6056 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2588 49),(R Z7083 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4773,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1107,(R (R Z5412 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u103 Z2019 103),Z6280,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2822,(R (R Z7409 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z495,(R (R Z4891 u60 60) u124 124),Z495,Z495⟩,⟨Z1227,(R (R Z5549 u62 62) u126 126),Z1227,Z1227⟩,⟨(R u99 Z2230 99),(R Z6456 u88 88),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3049 u124 124),(R (R Z7567 u88 88) u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z606,Z5084,Z606,Z606⟩,⟨(R u29 Z1468 29),Z5742,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3454⟩⟩,⟨⟨⟨Z173,Z3800,Z173,Z173⟩,⟨Z989,Z5299,Z989,Z989⟩,⟨(R (R Z1760 u97 97) u102 102),Z6108,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2650 u60 60),(R (R Z7199 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4798,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1143 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2849,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2849,Z2849⟩⟩,⟨⟨Z511,Z4948,Z511,Z511⟩,⟨Z1321,Z5603,Z1321,Z1321⟩,⟨Z2270,(R Z6520 u92 92),Z2270,Z2270⟩,⟨Z3261,(R Z7645 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5112 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u40 Z2452 40),(R Z6828 u88 88),(R u40 Z2452 40),(R u40 Z2452 40)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3527,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z715,Z5121,Z715,Z715⟩,⟨(R u93 Z1497 93),Z5859,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6838 u92 92),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,⟨Z994,(R (R Z5308 u62 62) u126 126),Z994,Z994⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z6122 u88 88),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2660,(R Z7247 u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z346 103),Z4803,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1148,Z5448,Z1148,Z1148⟩,⟨(R u109 Z2128 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2854 40),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z524,Z4960,Z524,Z524⟩,⟨Z1343,Z5613,Z1343,Z1343⟩,⟨Z2281,Z6548,Z2281,Z2281⟩,⟨Z3274,(R Z7677 u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z5172,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5972 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1010,Z5336,Z1010,Z1010⟩,⟨Z1838,Z6178,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z7308 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4834,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1196 u88 88),Z5493,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2175,Z6378,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,(R (R Z4999 u60 60) u124 124),Z556,Z556⟩,⟨Z1382,(R (R Z5661 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,(R (R Z5205 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1590 93),Z6016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z6987 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z4753,Z276,Z276⟩,⟨(R u93 Z1070 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R (R Z6235 u16 16) u80 80),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2802,Z7387,Z2802,Z2802⟩⟩,⟨⟨Z471,(R (R Z4857 u62 62) u126 126),Z471,Z471⟩,⟨Z1213,(R (R Z5529 u60 60) u124 124),Z1213,Z1213⟩,⟨(R Z2211 u35 35),Z6428,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3021 u60 60),Z7496,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z580,Z5069,Z580,Z580⟩,⟨Z1416,(R (R Z5715 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3394⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,⟨Z967,Z5246,Z967,Z967⟩,⟨(R (R Z1654 u88 88) u92 92),Z6074,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2605 113),(R Z7112 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4783,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1117,Z5419,Z1117,Z1117⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R Z6300 u16 16) u80 80),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2831,(R (R Z7416 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z500,(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),Z500,Z500⟩,⟨(R Z1278 u17 17),Z5573,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2246,(R Z6478 u88 88),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7587 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5089,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 Z1474 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z5126,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6846,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z183,Z3848,Z183,Z183⟩,⟨Z998,(R (R Z5312 u62 62) u126 126),Z998,Z998⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6132,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2667,(R (R Z7293 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z356,(R (R Z4811 u62 62) u126 126),Z356,Z356⟩,⟨Z1158,Z5457,Z1158,Z1158⟩,⟨Z2150,(R (R Z6346 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u40 Z2859 40),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z541,Z4965,Z541,Z541⟩,⟨(R Z1355 u92 92),(R (R Z5640 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2291 u124 124),Z6558,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3300,(R Z7717 u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z5179,Z894,Z894⟩,⟨(R u29 Z1556 29),Z5980,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z5341,Z1025,Z1025⟩,⟨(R u99 Z1852 99),(R Z6188 u88 88),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2734,Z7330,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4838,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1200,(R (R Z5503 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2179,Z6388,Z2179,Z2179⟩,⟨Z2942,(R (R Z7477 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z561,(R (R Z5009 u60 60) u124 124),Z561,Z561⟩,⟨Z1402,(R (R Z5690 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z929,Z5211,Z929,Z929⟩,⟨(R u93 Z1594 93),Z6034,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z287,(R (R Z4765 u60 60) u124 124),Z287,Z287⟩,⟨(R u93 Z1083 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6248 u88 88),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2811 u39 39),(R (R (R Z7400 u16 16) u80 80) u92 92),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z478,Z4864,Z478,Z478⟩,⟨Z1217,Z5535,Z1217,Z1217⟩,⟨Z2219,Z6438,Z2219,Z2219⟩,⟨Z3041,(R Z7507 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u16 16),Z5073,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,(R (R Z5735 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2359 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3427⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨Z979,(R (R Z5256 u62 62) u126 126),Z979,Z979⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z6086,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z331,Z4787,Z331,Z331⟩,⟨Z1127,Z5427,Z1127,Z1127⟩,⟨(R u40 (R u38 Z2046 38) 40),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2840,(R (R Z7422 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z504,Z4917,Z504,Z504⟩,⟨(R u93 Z1292 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2255,(R Z6494 u92 92),Z2255,Z2255⟩,⟨Z3234,(R (R Z7633 u88 88) u92 92),Z3234,Z3234⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5098,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6808,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨(R Z745 u16 16),(R (R Z5136 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5871 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6868,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z187,Z3857,Z187,Z187⟩,⟨Z1002,Z5317,Z1002,Z1002⟩,⟨(R u40 Z1830 40),Z6148,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2676 u124 124),(R (R Z7297 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u40 Z363 40),Z4816,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1167,Z5466,Z1167,Z1167⟩,⟨Z2158,(R Z6354 u88 88),Z2158,Z2158⟩,⟨Z2871,(R (R Z7449 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z545,(R (R Z4976 u60 60) u124 124),Z545,Z545⟩,⟨(R Z1359 u92 92),Z5649,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2299 45),Z6566,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7749,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u17 17),(R (R Z5187 u60 60) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1566 29),(R Z5988 u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z4739,Z255,Z255⟩,⟨(R Z1038 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,Z6196,Z1859,Z1859⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7338 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4846 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1205,Z5517,Z1205,Z1205⟩,⟨Z2184,Z6398,Z2184,Z2184⟩,⟨Z2992,(R (R Z7482 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z565,(R (R Z5044 u60 60) u124 124),Z565,Z565⟩,⟨(R Z1407 u92 92),(R (R Z5699 u60 60) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),Z6696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3722,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z933 u81 81),Z5221,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1624,Z6046,Z1624,Z1624⟩,⟨(R u49 Z2577 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4769,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1096,(R (R Z5406 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u38 Z1949 38),Z6272,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u103 Z2819 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z489,(R (R Z4887 u62 62) u126 126),Z489,Z489⟩,⟨Z1221,Z5541,Z1221,Z1221⟩,⟨(R u99 Z2224 99),(R (R Z6450 u88 88) u92 92),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3046 u124 124),Z7547,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z593,Z5077,Z593,Z593⟩,⟨(R Z1437 u60 60),Z5739,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2383 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3437⟩⟩,⟨⟨⟨Z166,Z3794,Z166,Z166⟩,⟨(R Z985 u81 81),(R (R Z5265 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1752,Z6094,Z1752,Z1752⟩,⟨Z2644,(R (R Z7196 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u103 Z335 103),Z4795,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1140,Z5432,Z1140,Z1140⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z6324 u16 16) u80 80),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u40 Z2846 40),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z508,Z4939,Z508,Z508⟩,⟨Z1307,(R (R Z5595 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z2266 u60 60),(R Z6512 u92 92),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3244,(R (R Z7639 u88 88) u92 92),Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5103,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5842,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6819 u88 88),Z2435,Z2435⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z749 u16 16),(R (R Z5145 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1529 93),Z5954,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,⟨Z1006,(R (R Z5325 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨(R Z2680 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4824 u62 62) u126 126),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1190,Z5472,Z1190,Z1190⟩,⟨Z2166,Z6362,Z2166,Z2166⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7468 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z550,Z4981,Z550,Z550⟩,⟨Z1370,Z5656,Z1370,Z1370⟩,⟨(R u45 Z2312 45),Z6640,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z7822,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,(R (R Z5192 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1580 93),Z6006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z6954,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4747,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u29 Z1044 29),(R (R Z5361 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6218,Z1871,Z1871⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7352 u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4852,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1209,Z5521,Z1209,Z1209⟩,⟨Z2188,Z6412,Z2188,Z2188⟩,⟨(R Z2996 u124 124),(R (R Z7488 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z573,(R (R Z5056 u62 62) u126 126),Z573,Z573⟩,⟨(R Z1411 u92 92),(R (R Z5707 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2329,(R Z6736 u88 88),Z2329,Z2329⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z957 u17 17),(R (R Z5232 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1630 u16 16),(R Z6058 u92 92),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2590 49),Z7085,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z4774,Z300,Z300⟩,⟨Z1108,(R (R Z5413 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6288,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2823 103),(R (R Z7410 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z496,(R (R Z4895 u60 60) u124 124),Z496,Z496⟩,⟨Z1254,Z5566,Z1254,Z1254⟩,⟨(R u99 Z2235 99),(R Z6468 u88 88),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3050 u124 124),(R Z7568 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5085 u60 60) u124 124),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1469 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3455⟩⟩,⟨⟨⟨Z174,Z3818,Z174,Z174⟩,⟨Z990,(R (R Z5300 u60 60) u124 124),Z990,Z990⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6110 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2651,(R (R Z7200 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z342 103),Z4799,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1144 u88 88),(R (R Z5441 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2850 40),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z512,(R (R Z4949 u60 60) u124 124),Z512,Z512⟩,⟨Z1322,Z5604,Z1322,Z1322⟩,⟨Z2272,(R Z6524 u92 92),Z2272,Z2272⟩,⟨Z3263,(R Z7668 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5113 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2458 u16 16),(R Z6829 u92 92),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31349 ok31349)
