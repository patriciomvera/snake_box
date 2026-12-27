import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s22805 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1080981569252753494) (lf 90119) (lf 90119)) (node (lf 10920940896786378440712) (lf 1008911876090232872) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874249) (lf 7674593206973476683784) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792662171728) (lf 7969930296323065118788) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624270987) (lf 116558433779736) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8265096202707324796972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531287650886656068) (lf 118756651761676) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 135255501242552)) (node (node (lf 117108257235077) (lf 112160655638556) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511025036863824265240) (lf 8855446060660679245876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810643) (lf 114360215797796) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 156134677913620) (lf 7822239229252087496734) (lf 156134677913620) (lf 156134677913620)) (node (lf 1581121) (lf 9372026963314640552008) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 108862657576996) (lf 16577798375) (lf 16577798375)) (lf 10940022812))) (node (node (node (lf 7158066364012550996100) (lf 86871619387416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 16107044904) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 7969876220142187741192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577880275) (lf 114362497499206) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 86871887822876) (lf 13758603405) (lf 13758603405)) (node (lf 103916265447573) (lf 9371765740242601426990) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 8707836058382994440206) (lf 65426915254343) (lf 65426915254343)) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 9371954881531346681884) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 116560447045686) (lf 417835) (lf 417835)) (node (lf 1040415) (lf 118759604551736) (lf 1040415) (lf 1040415)) (lf 3244369)) (node (node (lf 319523) (lf 7822338308443889827870) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 16175145161) (lf 7969876236634862157862) (lf 16175145161) (lf 16175145161)) (lf 1335336))) (node (node (node (lf 7231862348606289805445) (lf 7895981166252251250712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 8855220876281263800364) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 8707836055084459556872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 129756331606096) (lf 2023543) (lf 2023543))) (node (node (lf 1171597) (lf 7527046286976412385308) (lf 1171597) (lf 1171597)) (node (lf 65424767508503) (lf 117659421818926) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 8560172037099036901396) (lf 53332287348821) (lf 53332287348821)) (lf 3391773)) (node (node (lf 7895918115861830975622) (lf 6641602572536254922782) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499765) (lf 8265060184905422045248) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 130855172161606) (lf 1990887) (lf 1990887)) (lf 3309923)) (node (node (lf 125906229436549) (lf 8855446048566051340318) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 76974940848136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016382146554406048989228) (lf 8781713119864653971494) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 963870386754863158))) (node (node (node (lf 13356032135) (lf 8855256894083166552088) (lf 13356032135) (lf 13356032135)) (node (lf 1433773) (lf 7822320301741961707564) (lf 1433773) (lf 1433773)) (node (lf 16174948557) (lf 114358605185036) (lf 16174948557) (lf 16174948557)) (lf 140204310192311)) (node (node (lf 1220629) (lf 9371756723147742019612) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8265006135112823734324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 9076626829067826954262) (lf 123709622509769) (lf 123709622509769)) (lf 3440941)) (node (node (lf 10330428896601853558792) (lf 8264925058224903012382) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309039) (lf 8265060189303468556360) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 2015350) (lf 16443580645) (lf 16443580645)) (lf 3375485)) (node (node (lf 1035927981531652258) (lf 1144009971319816232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 107761266884616) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 114361557975096) (lf 140203907735727) (lf 140203907735727)) (lf 1080976071694614604)))) (node (node (node (node (lf 1138821) (lf 6641530511643681980440) (lf 1138821) (lf 1138821)) (node (lf 7181017131) (lf 954873077803057192) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 8781397851398063046664) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192074449) (lf 8560262135479863541828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797112474035109892) (lf 139648178307096) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 9371954890327439704108) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 90169483231246) (lf 134704470319301) (lf 134704470319301)) (lf 25502318652)) (node (node (lf 117110136348821) (lf 9371864809538799108124) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 1343524) (lf 15101305045) (lf 15101305045)) (lf 3473729)) (node (node (lf 120956816359564) (lf 9371765731446508404766) (lf 120956816359564) (lf 120956816359564)) (node (lf 175926223028284) (lf 131955086458956) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 8707908128071660404772) (lf 16040911047) (lf 16040911047)) (lf 1080953531236483100))) (node (node (node (lf 2483134469) (lf 9371657641756916432920) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 1080980466318344232) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 107761266884616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679253) (lf 8707908146763358076998) (lf 7852679253) (lf 7852679253))) (node (node (lf 112711552835717) (lf 8855148809891132719132) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 9371810776238875213870) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 7674521155976508391444) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 87421443301511) (lf 810734797835272222) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 139650191573046) (lf 1548459) (lf 1548459)) (node (lf 123709823844560) (lf 1507384) (lf 123709823844560) (lf 123709823844560)) (lf 3408215)) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 139652339056726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 7969885243834116915238) (lf 16040943819) (lf 16040943819)) (lf 11544059948))) (node (node (node (lf 1543626759) (lf 6715398552731947221016) (lf 1543626759) (lf 1543626759)) (node (lf 11142328842320922066958) (lf 98967589650476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1712209) (lf 8781695088973470040072) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 8781695132953935151192) (lf 16577880279) (lf 16577880279))) (node (node (lf 1712271) (lf 8855211860285916020764) (lf 1712271) (lf 1712271)) (node (lf 93696104703966975552176150) (lf 8265096203806836424750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 8560226080294565445652) (lf 53332287348761) (lf 53332287348761)) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 94568603549726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 123158187999296) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 130855843250256) (lf 1925315) (lf 1925315)) (lf 3342701)) (node (node (lf 1026919682161262724) (lf 900814488306286632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 8707502788712033533960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080994218402152652) (lf 7305793459875714990136) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 12885450816))) (node (node (node (lf 9740205152082650513412) (lf 8265006119719660945432) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1974445) (lf 9371846803936382615596) (lf 1974445) (lf 1974445)) (node (lf 16175079633) (lf 8707601870102859120652) (lf 16175079633) (lf 16175079633)) (lf 16577896633)) (node (node (lf 46732801155093) (lf 8264961085922410414108) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 7896107282434980642868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 8560172038198548529174) (lf 119311441666201) (lf 119311441666201)) (lf 3457327)) (node (node (lf 84122774184073) (lf 7379508364282998194206) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901)) (lf 3473789)) (node (node (lf 31338833174565) (lf 954862082686615592) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 127552476479496) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017710) (lf 8707908139066776682552) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 14362001475)))) (node (node (node (node (lf 1138823) (lf 8264843990133075312664) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 13690830888) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 7305739390291907379208) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177961) (lf 8707908145663846449220) (lf 16175177961) (lf 16175177961))) (node (node (lf 13758472331) (lf 9371954879332323426328) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864341) (lf 8264952088618760306734) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 129751902421006) (lf 134704470204565) (lf 134704470204565)) (lf 8523800687)) (node (node (lf 7822230220957885309074) (lf 131951865233436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 7527172402059630149686) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 118758396592166) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 1288063580368977934) (lf 7527172388865490616350) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559225) (lf 8855392030659290234956) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 130852890460196) (lf 15503777959) (lf 15503777959)) (lf 10940039198))) (node (node (node (lf 11074084997) (lf 900803493189976088) (lf 11074084997) (lf 11074084997)) (node (lf 12684992677) (lf 1080987063388209192) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 8707754990291166740488) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852433461) (lf 134153707094086) (lf 7852433461) (lf 7852433461))) (node (node (lf 25840603750411) (lf 864776894657396764) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 8265042160611307880494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 127553281785876) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 118207768879239) (lf 918821190502776862) (lf 118207768879239) (lf 118207768879239)) (node (lf 104466222563498) (lf 8265105215404137693238) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101264080) (lf 127556503011396) (lf 15101264080) (lf 15101264080)) (lf 3318163)) (node (node (lf 29140078370853) (lf 139648580960286) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 8265105231896812109908) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584194667) (lf 8707800042780114944038) (lf 7584194667) (lf 7584194667)) (lf 1080958479508570156))) (node (node (node (lf 10134560903) (lf 8855220865286147522584) (lf 10134560903) (lf 10134560903)) (node (lf 12819226791) (lf 7527136367765052981292) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 130851011411976) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783927) (lf 134154915053656) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712265) (lf 8264925057125391384604) (lf 1712265) (lf 1712265)) (node (lf 105015777091751) (lf 8855446057362144362542) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 129752305074196) (lf 48933972287513) (lf 48933972287513)) (lf 3260709)) (node (node (lf 48929945346069) (lf 8855211861385427648542) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 8265096213702441074752) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1769560) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 56628003282983) (lf 1008900880973791272) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575462789314) (lf 7674512142180183867400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080994217999302828) (lf 107764488110136) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 963880277192015907))) (node (node (node (lf 110511187370117) (lf 7822320290746845429784) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 9002839847275296391180) (lf 14295916691) (lf 14295916691)) (lf 16443580633)) (node (node (lf 117108257235091) (lf 9371810766343270563868) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 8265060178308352278580) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493337) (lf 8560226081394077073430) (lf 123709622493337) (lf 123709622493337)) (lf 3359031)) (node (node (lf 119309428007063) (lf 7896017198347805163550) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575583) (lf 7896161336625625464904) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 101166076067876) (lf 7449944167) (lf 7449944167)) (lf 3383707)) (node (node (lf 57728185999399) (lf 12214255656) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852101) (lf 6125057697579801018376) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144045712696983726) (lf 130854232637496) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 6715326495137909162008) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1080976068271767592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 9002839845076273135624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986913395) (lf 134153572876356) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246853) (lf 6641539521041959993372) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 90169483231246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114775742)) (node (node (lf 1237015) (lf 8855392004271011168284) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 8855337975369133785142) (lf 516157) (lf 516157)) (node (lf 1040481) (lf 1359910) (lf 1040481) (lf 1040481)) (lf 3342661)) (node (node (lf 12751986838) (lf 8265042151815214858270) (lf 12751986838) (lf 12751986838)) (node (lf 581699) (lf 9371954907919625748556) (lf 581699) (lf 581699)) (node (lf 13282128667113555558440) (lf 7969822193439333613606) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1144003926154002462))) (node (node (node (lf 13221601413) (lf 6420241640352802766872) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 7527055302971760164908) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 7969930263337716285448) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547861) (lf 118761215164496) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671480967) (lf 963856087935942684) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 8265060175009817395246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 91269397528596) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326231)) (node (node (lf 100615985488007) (lf 1008893184392364062) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575901) (lf 109964048269376) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 114362497499206) (lf 1990885) (lf 1990885)) (lf 3539297)) (node (node (lf 88255274414891845003001860) (lf 9371900839435329765406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 9372026969911710318676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584194605) (lf 118758396592166) (lf 7584194605) (lf 7584194605)) (lf 918833290969448500))) (node (node (node (lf 11208351879) (lf 8855247886883911794712) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 8855301941074556616748) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579145) (lf 91268860657676) (lf 132505178579145) (lf 132505178579145)) (node (lf 140204310421719) (lf 130857722298476) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 100067638165556) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 127553416003606) (lf 123709622509781) (lf 123709622509781)) (lf 3457321)) (node (node (lf 31337759285257) (lf 7527055295275178770462) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 8855401031261475225664) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 130857722298476) (lf 7852564549) (lf 7852564549)) (lf 3342711)) (node (node (lf 88859811120685952352403462) (lf 11677319208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 82472499068936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856897071) (lf 9002902921859335503928) (lf 62129856897071) (lf 62129856897071)) (lf 13690830915))) (node (node (node (lf 2885787659) (lf 112160387203096) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 107761535320076) (lf 1744981) (lf 1744981)) (lf 135256306680024)) (node (node (lf 86321931657349) (lf 7896107269240841109532) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542185) (lf 131953475846196) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 129752439291926) (lf 15101272265) (lf 15101272265)) (lf 3309881)) (node (node (lf 7969822186296669536392) (lf 7084369466302363254814) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325175) (lf 8855401035659521736776) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 107763145932836) (lf 7449927751) (lf 7449927751)) (lf 10201096216)) (node (node (lf 57727112224777) (lf 1144014369366392872) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 9002749773083725561864) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913489) (lf 8560181070686570725444) (lf 62129856913489) (lf 62129856913489)) (lf 17047249022))))) (node (node (node (node (node (lf 286739) (lf 1144031964036055126) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1080969471201902632) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7969741112153366380552) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792662138960) (lf 8560226106682844512324) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 909820592747806859) (lf 117657945423896) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 1531272257522401300) (lf 8781713105571002810380) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 134155989614776)) (node (node (lf 117110136316053) (lf 7896125283639350624284) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511056563710483300376) (lf 9371954894725486215220) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810635) (lf 127554355527716) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 156134677913612) (lf 7896026205547059920926) (lf 156134677913612) (lf 156134677913612)) (node (lf 1441187619047702584) (lf 116561923440716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 8560262117887677497380) (lf 15638257863) (lf 15638257863)) (lf 10469531676))) (node (node (node (lf 2483101701) (lf 7822131139562495524888) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 17046683688) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 8560172030501967134728) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 8560262136579375169606) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758734477) (lf 7822131141761518780444) (lf 13758734477) (lf 13758734477)) (node (lf 134702859493557) (lf 105564793733166) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 129751902421006) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 87421443301523) (lf 9372026939125384740892) (lf 87421443301523) (lf 87421443301523)) (node (lf 1414164371881738282) (lf 117659958689846) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843297) (lf 127555697705016) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 352291) (lf 7896125284738862252062) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 139652204838996) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 8707745999584586399782) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 139648916504616))) (node (node (node (lf 1006706695) (lf 8264916047727113371672) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 9371729710346070769708) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 8781623031379431981064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975031351) (lf 130855843250256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14026924173) (lf 94568469331996) (lf 14026924173) (lf 14026924173)) (node (lf 65424633258023) (lf 123156980039726) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 7674737328758622568468) (lf 48934106603593) (lf 48934106603593)) (lf 3440925)) (node (node (lf 7896026205551489900690) (lf 6715389548831227346974) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 8855355995265201438784) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 1622086) (lf 1892547) (lf 1892547)) (lf 3260777)) (node (node (lf 810742502000967812) (lf 9371954882630858309662) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 8707493781512778776584) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 129753513033766) (lf 132507057873101) (lf 132507057873101)) (lf 1080963977066709046))) (node (node (node (lf 7305658333200028598407) (lf 9371765728147973521432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581231) (lf 7896107278036934131756) (lf 1581231) (lf 1581231)) (node (lf 132506252353737) (lf 127552744914956) (lf 132506252353737) (lf 132506252353737)) (lf 9372058511608756486326)) (node (node (lf 29139004465171) (lf 7084369465202851627036) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 8855301945472603127860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 101165136543766) (lf 15101272279) (lf 15101272279)) (lf 3457325)) (node (node (lf 10330573028832560988180) (lf 8855220868584682405918) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 8855355999663247949896) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 6789149506826970382372) (lf 15638241477) (lf 15638241477)) (lf 3391869)) (node (node (lf 1035923583015338118) (lf 900818886352863272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 108860778528776) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 8707836081472738623544) (lf 140203773485231) (lf 140203773485231)) (lf 1144026466477916236)))) (node (node (node (node (lf 1204357) (lf 7084252369413516525592) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 963880277192015912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 9002758780282980319240) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194345) (lf 8707836088069808390212) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797121270128132100) (lf 8855392002071987912728) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 9372026947921477763116) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510599237781) (lf 91268994875406) (lf 121510599237781) (lf 121510599237781)) (lf 25502253116)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 101166210285606) (lf 15101305037) (lf 15101305037)) (lf 3506497)) (node (node (lf 120958896808084) (lf 105563719991326) (lf 120958896808084) (lf 120958896808084)) (node (lf 175926223028280) (lf 139651667968076) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015)) (lf 774708756708950046))) (node (node (node (lf 4630618117) (lf 783709901133512728) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 1008923970718318632) (lf 11611234469) (lf 11611234469)) (node (lf 59928551661581) (lf 7674737322161552801800) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679221) (lf 127556637229126) (lf 7852679221) (lf 7852679221))) (node (node (lf 112711552966797) (lf 9371657643955939688476) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460757) (lf 109962840309806) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415315) (lf 90169885884436) (lf 135804250415315) (lf 135804250415315)) (lf 3514795)) (node (node (lf 100615985504407) (lf 819741997224230942) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564851) (lf 7896161326730020814902) (lf 1564851) (lf 1564851)) (node (lf 123709823844560) (lf 108864805060676) (lf 123709823844560) (lf 123709823844560)) (lf 3178841)) (node (node (lf 1400995) (lf 117658348077086) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 131956428636256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 9002902911963730853926) (lf 16040943787) (lf 16040943787)) (lf 13087637548))) (node (node (node (lf 4764852231) (lf 95667712540696) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 8855247897879028072492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880247) (lf 8781713147352444665944) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155209) (lf 7527055294175667142684) (lf 1155209) (lf 1155209)) (node (lf 93696104730989123407757334) (lf 8855392014166615818286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 114359142055956) (lf 48934106505241) (lf 48934106505241)) (lf 3359007)) (node (node (lf 1253401) (lf 7822194193255813709854) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 131954281152576) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1704016) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 918828887084204072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 81372987424776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152620) (lf 7969876246530466807864) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 918844280247222339))) (node (node (node (lf 10268778631) (lf 8855301930079440338968) (lf 10268778631) (lf 10268778631)) (node (lf 1974465) (lf 112161729380396) (lf 1974465) (lf 1974465)) (node (lf 1080987069898653896) (lf 90169349013516) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577798361)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 8265042163909842763828) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 107762206408726) (lf 14564384921) (lf 14564384921)) (lf 3391797)) (node (node (lf 101715094462613) (lf 7527082316872943042590) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341855) (lf 123158724870216) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 7305739405685070168100) (lf 16443547845) (lf 16443547845)) (lf 3506557)) (node (node (lf 22542605918217) (lf 1008905279020367912) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 129751499767816) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317913796782) (lf 127555697705016) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 8855139800492854706200) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 954875276826345512) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 7674674271766769500168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145169) (lf 127556503011396) (lf 16175145169) (lf 16175145169))) (node (node (lf 95118293049483) (lf 9372026936926361485336) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 9371756733043346669614) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 130851414065166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720444884563640382)) (node (node (lf 7822230218758660702340) (lf 139648446742556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 109963377180726) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 127554489745446) (lf 14832738461) (lf 14832738461)) (lf 3227973)) (node (node (lf 105014031999119) (lf 109961766567966) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 8265105227498765598796) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 134151425392676) (lf 1908841) (lf 1908841)) (lf 10603749406))) (node (node (node (lf 13221568645) (lf 918817891967893528) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 1144037459110920232) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 8781541966586139164680) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724904574675183108148) (lf 8560262142076933308496) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 25840603750407) (lf 900805692213231644) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759956) (lf 8855337970971087274030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 129752305074196) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 118209782161559) (lf 10603528222) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 129755526299716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408225)) (node (node (lf 55528357437477) (lf 7896161313535881281566) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 8855401042256591503444) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742765) (lf 114360350015526) (lf 7315742765) (lf 7315742765)) (lf 1144008874291871788))) (node (node (node (lf 11208302727) (lf 9371729699350954491928) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 105564659515436) (lf 11745419407) (lf 11745419407)) (node (lf 1513262256791060552) (lf 134149546344456) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577781975) (lf 8781713156148537688168) (lf 16577781975) (lf 16577781975))) (node (node (lf 114358739894408) (lf 8855220867485170778140) (lf 114358739894408) (lf 114358739894408)) (node (lf 135802505339063) (lf 9371954891426951331886) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287234073) (lf 134150351650836) (lf 53332287234073) (lf 53332287234073)) (lf 3309861)) (node (node (lf 31337759301641) (lf 6641611579735509680158) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 8855392024062220468288) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 129757942218856) (lf 7047258181) (lf 7047258181)) (lf 3277173)) (node (node (lf 56628540153895) (lf 1080958476085461032) (lf 56628540153895) (lf 56628540153895)) (node (lf 963880284776317062) (lf 8559955857719852957704) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 7969885253729721565240) (lf 1957999) (lf 1957999)) (lf 963880277192015939))) (node (node (node (lf 13490135177) (lf 7896107267041817853976) (lf 13490135177) (lf 13490135177)) (node (lf 7717953587) (lf 9371864818334892130348) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 101164465455116) (lf 16309215443) (lf 16309215443)) (lf 16443580601)) (node (node (lf 99516339626131) (lf 7527172387765978988572) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 8855355988668131672116) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 114359276273686) (lf 14564368585) (lf 14564368585)) (lf 3178809)) (node (node (lf 119309428007049) (lf 8264952079822667284510) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114341567) (lf 8265096218100487585864) (lf 17114341567) (lf 17114341567)) (node (lf 7047274567) (lf 7305793448880598712356) (lf 7047274567) (lf 7047274567)) (lf 774708756306296856)) (node (node (lf 57727112241161) (lf 963870381587218472) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 6789140484234552836104) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 134152767569976) (lf 1974385) (lf 1974385)) (lf 16107044931)))) (node (node (node (node (lf 1335435) (lf 7084261376612771282968) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1144026463994478632) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 101164197019656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577896691) (lf 7969930297422576746566) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 6715326497336932417564) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 7896026214343152943150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 101164599672846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114710206)) (node (node (lf 30238650343447) (lf 8855401011470265925660) (lf 30238650343447) (lf 30238650343447)) (node (lf 499755) (lf 9371846809433940754486) (lf 499755) (lf 499755)) (node (lf 794655) (lf 107764488110136) (lf 794655) (lf 794655)) (lf 3162439)) (node (node (lf 12751986830) (lf 8855337962174994251806) (lf 12751986830) (lf 12751986830)) (node (lf 1614019) (lf 9372026965513663807564) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 8560118003799113007142) (lf 16175145191) (lf 16175145191)) (lf 94568939094056))) (node (node (node (lf 11074183301) (lf 7527046284777389129752) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8560226073697495678984) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 8707908152260916215888) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222791) (lf 1008892084880736284) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 8855355985369596788782) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 8707691946493453205524) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3408153)) (node (node (lf 118208171532423) (lf 1080950779504033822) (lf 118208171532423) (lf 118208171532423)) (node (lf 532541) (lf 8265042170506912530496) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 118760544075846) (lf 1876163) (lf 1876163)) (lf 3162467)) (node (node (lf 88255274414894044026257412) (lf 8265105202209998159902) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 8855446079352376918102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129722466349) (lf 8707908129171172032550) (lf 62129722466349) (lf 62129722466349)) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 7379517368183718068248) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 9371810775139363586092) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 101164465455116) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421687) (lf 134156257230956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 8264961099116549947444) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764553) (lf 130851950936086) (lf 119311441764553) (lf 119311441764553)) (lf 3162411)) (node (node (lf 48929945329673) (lf 95668115193886) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 8855446067257749012544) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1933420) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 100617059360903) (lf 954858784151683112) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 108863999754296) (lf 69826572574767) (lf 69826572574767)) (lf 954875282128011340))) (node (node (node (lf 9597722763) (lf 7896125281440327368728) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 131952938975276) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 108861046964236) (lf 64327403610181) (lf 64327403610181)) (lf 135256306679992)) (node (node (lf 99516339658901) (lf 8265042150715703230492) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 91270471270436) (lf 15101272217) (lf 15101272217)) (lf 3359035)) (node (node (lf 972878684850667656) (lf 7379517371482252951582) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 9371909869724328706120) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 7969885242734605287460) (lf 7449927719) (lf 7449927719)) (lf 1080953530968047640)) (node (node (lf 57728185999369) (lf 900825483422728232) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 90169080578056) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722695761) (lf 8707755023276515573828) (lf 62129722695761) (lf 62129722695761)) (lf 963886879429279828))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144046257687216240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 918844280247222312) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 8560036922513145774088) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657386792527921232) (lf 8781587035567761784900) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 8265105209906579554348) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886656020) (lf 129751768203276) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 25502318700)) (node (node (lf 99516339626117) (lf 8265060165114212745244) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 9372026952319524274228) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 129753378816036) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 1279055281468375052) (lf 8264961087021922041886) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047702584) (lf 117661435084876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 8707836070477622345764) (lf 15638257831) (lf 15638257831)) (lf 954852741669879836))) (node (node (node (lf 4630585349) (lf 8264852997332330070040) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 963886874261880872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 8707745983091911983112) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108019665060905138) (lf 8707836089169320017990) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 95118293049477) (lf 7895918118056491204636) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 7896071250339426730030) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 82473304375316) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 100615582834835) (lf 774706000279437342) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 123157516910646) (lf 1564861) (lf 1564861)) (node (lf 193520556769360) (lf 129754720993336) (lf 193520556769360) (lf 193520556769360)) (lf 3424597)) (node (node (lf 417827) (lf 8265060166213724373022) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 123159664394326) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 8781532975879558823974) (lf 7449976939) (lf 7449976939)) (lf 819749701120606252))) (node (node (node (lf 2617319431) (lf 8855211858086892765208) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 7084360466799689891884) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 118756383326216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13798700558169410289718) (lf 134154378182736) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1171593) (lf 7895981168451274506268) (lf 1171593) (lf 1171593)) (node (lf 93694038668630720082395158) (lf 131953073193006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 8560181044298291658772) (lf 48934106603545) (lf 48934106603545)) (lf 3473693)) (node (node (lf 7896026202252887867526) (lf 7379472335485979164702) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499757) (lf 116561118134336) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 127557308317776) (lf 1892515) (lf 1892515)) (lf 3309929)) (node (node (lf 1026919682631049378) (lf 9372026940224896368670) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 7305550239107557474312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307900154029) (lf 130853024677926) (lf 130307900154029) (lf 130307900154029)) (lf 1144014371850010678))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (node (lf 1974447) (lf 8265042159511796252716) (lf 1974447) (lf 1974447)) (node (lf 15101206729) (lf 129751768203276) (lf 15101206729) (lf 15101206729)) (lf 16577896681)) (node (node (lf 29139004497941) (lf 7379517370382741323804) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 109963242962996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 7305793441184017317910) (lf 123709622509721) (lf 123709622509721)) (lf 3506477)) (node (node (lf 10330573028832560988168) (lf 9371729702649489375262) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341879) (lf 9371864833728054919240) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3416479)) (node (node (lf 1035927981061849222) (lf 918833285130780712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 114358336749576) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773452463) (lf 9002983986652628320312) (lf 140203773452463) (lf 140203773452463)) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 7379400274593406222360) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1080973869248479272) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 91268592222216) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194321) (lf 8781623064364780814404) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537246859) (lf 8855401009271242670104) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 114358739402766) (lf 119311307415701) (lf 119311307415701)) (lf 208914994790460)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639129) (lf 8855301946572114755638) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 107763280150566) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 120958896808076) (lf 7896071241543333707806) (lf 120958896808076) (lf 120958896808076)) (node (lf 175926223011896) (lf 7896161338824648720460) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781959) (lf 8781713118765142343716) (lf 16577781959) (lf 16577781959)) (lf 819744752982736926))) (node (node (node (lf 4630814725) (lf 810731499300388888) (lf 4630814725) (lf 4630814725)) (node (lf 11611234445) (lf 1080981565829988392) (lf 11611234445) (lf 11611234445)) (node (lf 1495254455284244548) (lf 7969885227341442498568) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 7852564565) (lf 129755660517446) (lf 7852564565) (lf 7852564565))) (node (node (lf 7527046286980775231620) (lf 810733698323644444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 7822320302841473335342) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 101165002326036) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 118208171548823) (lf 864777994169024542) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 8265096208204882935862) (lf 1564843) (lf 1564843)) (node (lf 15101296856) (lf 114362363281476) (lf 15101296856) (lf 15101296856)) (lf 3277145)) (node (node (lf 1466531) (lf 123155906297886) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 139653010145376) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071986469458493610) (lf 108862791794726) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 954857689941966892))) (node (node (node (lf 2617434119) (lf 7895990173451506008088) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 7379517379178834346028) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418185) (lf 8781713103371979554824) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783975) (lf 129756868477016) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026907785) (lf 95667980976156) (lf 14026907785) (lf 14026907785)) (node (lf 101717107957927) (lf 8265105211006091182126) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 118757188632596) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 13745439023113) (lf 7895981169550786134046) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 139650862661696) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 127557845188696) (lf 1990819) (lf 1990819)) (lf 3408241)) (node (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 7231790284410349322248) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080994218401956012) (lf 8560172056890246201400) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 13422362691))) (node (node (node (lf 110511187370119) (lf 9371810764144247308312) (lf 110511187370119) (lf 110511187370119)) (node (lf 131954281660588) (lf 7822338316140471222316) (lf 131954281660588) (lf 131954281660588)) (node (lf 14430150867) (lf 91268860657676) (lf 14430150867) (lf 14430150867)) (lf 16577798329)) (node (node (lf 86321931657363) (lf 7896071240443822080028) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 8855337974269622157364) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 7674737329858134196246) (lf 123709622493385) (lf 123709622493385)) (lf 3424565)) (node (node (lf 119307280507029) (lf 98966650126366) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575607) (lf 131954818023496) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 8560118002699601379364) (lf 16443547813) (lf 16443547813)) (lf 3539325)) (node (node (lf 57727112241189) (lf 1080962874132037672) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 130851011411976) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144046262788374702) (lf 9003074058645175894072) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 711652306692849688) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 963882476215304232) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 8560117987306438590472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1085498367919587536) (lf 129755526299716) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112710479093899) (lf 711654505716105244) (lf 112710479093899) (lf 112710479093899)) (node (lf 93089501971846011145191444) (lf 7084369475098456277038) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 1163278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114775790)) (node (node (lf 7822230220957683957892) (lf 7896161312436369653788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 7896107283534492270646) (lf 12953526425) (lf 12953526425)) (node (lf 1008927826794610844) (lf 129753513033766) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3260741)) (node (node (lf 104464276177038) (lf 7822320294045380313118) (lf 104464276177038) (lf 104464276177038)) (node (lf 1597507) (lf 9371909871923351961676) (lf 1597507) (lf 1597507)) (node (lf 62129453998121) (lf 7231952430489609371686) (lf 62129453998121) (lf 62129453998121)) (lf 13087522846))) (node (node (node (lf 10000375941) (lf 1008889885857480728) (lf 10000375941) (lf 10000375941)) (node (lf 15906218149) (lf 1144046255204073512) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 9002902895471056437256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662549) (lf 8707836094666878156880) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671480971) (lf 10469310492) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 112161863598126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 1212436) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178765)) (node (node (lf 100615985488019) (lf 954849988058611742) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 9371954895824997842998) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 130855037943876) (lf 1892581) (lf 1892581)) (lf 3490145)) (node (node (lf 29139809902597) (lf 8265096195010743402526) (lf 29139809902597) (lf 29139809902597)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584194661) (lf 8707836071577133973542) (lf 7584194661) (lf 7584194661)) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 7379508360984463310872) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 7896071249239915102252) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890756684) (lf 78074720927756) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16577781943) (lf 129757942218856) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 9371729701549977747484) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9372026949020989390894) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 101165136543766) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326245)) (node (node (lf 48929945346057) (lf 6715398556030482104350) (lf 48929945346057) (lf 48929945346057)) (node (lf 864795044384964764) (lf 9371900858127027437632) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258149) (lf 130857453863016) (lf 7047258149) (lf 7047258149)) (lf 3211639)) (node (node (lf 56628003266567) (lf 900815587817930792) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035937878814244998) (lf 81372987424776) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929839) (lf 8560181064089500958776) (lf 62129856929839) (lf 62129856929839)) (lf 1144024267454660680))) (node (node (node (lf 900803497552822404) (lf 8855337958876459368472) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3691405331) (lf 116559775957036) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 7969876222341210996748) (lf 14430134419) (lf 14430134419)) (lf 16443449529)) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 117659824472116) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307448473) (lf 118757322850326) (lf 119311307448473) (lf 119311307448473)) (lf 3211577)) (node (node (lf 828746454143238280) (lf 8855247890182446678046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 8855392028460266979400) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 7969876235535350530084) (lf 7047274535) (lf 7047274535)) (lf 819744752580083736)) (node (node (lf 31338833158153) (lf 1008906378532012072) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 8560027915313891016712) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946281) (lf 7674737355146901635140) (lf 62129856946281) (lf 62129856946281)) (lf 17046986878)))) (node (node (node (node (lf 1335443) (lf 7379409281792660979736) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 14362001448) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 7305793433487435923464) (lf 15772262603) (lf 15772262603)) (node (lf 16443662547) (lf 8560226107782356140102) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472325) (lf 7084261378811794538524) (lf 13758472325) (lf 13758472325)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 7969876223440722624526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204243271870)) (node (node (lf 47830836387863) (lf 9371909845535072895004) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 1040471) (lf 108863999754296) (lf 1040471) (lf 1040471)) (lf 3457357)) (node (node (lf 104464276177038) (lf 9371846796239801221150) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 8707691956389057855526) (lf 16175145189) (lf 16175145189)) (lf 98966985670696))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 7895990184446622285868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 114358336749576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443416757) (lf 127557308317776) (lf 16443416757) (lf 16443416757))) (node (node (lf 11745353871) (lf 1080949679992406044) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 9371864819434403758126) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 7305793440084505690132) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3424537)) (node (node (lf 118209782210711) (lf 1144001175226744862) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 8855337980866691924032) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 127556637229126) (lf 1876131) (lf 1876131)) (lf 3195235)) (node (node (lf 99517413499013) (lf 8855401012569777553438) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 9371954913417183887446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 8781695105466144456742) (lf 7315693613) (lf 7315693613)) (lf 12080144436))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 7527172396562072010796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 107761535320076) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204310323415) (lf 134156391448686) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161207443) (lf 7822230220953321111580) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 8855256909476329340980) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1228822) (lf 14564384981) (lf 14564384981)) (lf 3375405)) (node (node (lf 48932092846101) (lf 7822203200455068467230) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1949806) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 127005875364007) (lf 1008901980485435432) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 91268592222216) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735787) (lf 8707800052675719594040) (lf 140203907735787) (lf 140203907735787)) (lf 954875276826345539))) (node (node (node (lf 13624254603) (lf 8855355973274968883224) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 139649520484396) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 7969930265536739541004) (lf 64327403610133) (lf 64327403610133)) (lf 135256306548920)) (node (node (lf 117108525703317) (lf 8855337961075482624028) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638497305) (lf 8855392017465150701620) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 101166076067876) (lf 14564270233) (lf 14564270233)) (lf 3391803)) (node (node (lf 972878684850651272) (lf 7527091324072197799966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325167) (lf 8855446071655795523656) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 8560181053094384680996) (lf 6912794663) (lf 6912794663)) (lf 1144003925751349272)) (node (node (lf 10920724715757726105608) (lf 12885426216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57730333810761) (lf 6789149491433807593480) (lf 57730333810761) (lf 57730333810761)) (node (lf 13577312605488510992464) (lf 8781541999571487998020) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1080980469741125716))))) (node (node (node (node (node (lf 1106053) (lf 6420169582758764707864) (lf 1106053) (lf 1106053)) (node (lf 3020251147) (lf 13422362664) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 8707610875103090622472) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194349) (lf 114362363281476) (lf 16175194349) (lf 16175194349))) (node (node (lf 42334217805837) (lf 131951596797976) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 8855446056262632734764) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530389) (lf 130851279847436) (lf 119311307530389) (lf 119311307530389)) (lf 208914994790460)) (node (node (lf 117108525670533) (lf 8855355975473992138780) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107974297) (lf 105565330604086) (lf 101717107974297) (lf 101717107974297)) (node (lf 14765670602) (lf 130852890460196) (lf 14765670602) (lf 14765670602)) (lf 3440961)) (node (node (lf 103364630315148) (lf 8855256897381701435422) (lf 103364630315148) (lf 103364630315148)) (node (lf 1441187619047702584) (lf 123158993305676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 118758262374436) (lf 16577847527) (lf 16577847527)) (lf 1008892084880695324))) (node (node (node (lf 1409392645) (lf 8855148807692109463576) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1008922871206674472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 8781532959386884407304) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 118760544075846) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093893) (lf 8264852999531353325596) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713690646) (lf 7231799298206673846292) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3416479)) (node (node (lf 118207768879251) (lf 783713199668396062) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 131953610063926) (lf 1548467) (lf 1548467)) (node (lf 123709890961617) (lf 135252279214136) (lf 123709890961617) (lf 123709890961617)) (lf 3539285)) (node (node (lf 1351843) (lf 8855355976573503766558) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 131955757547606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 107763280150566) (lf 16040960235) (lf 16040960235)) (lf 918828892922937388))) (node (node (node (lf 4764803079) (lf 9371720692151699734552) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 7527082324569524437036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 8707908112678497615880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783987) (lf 8707908156658962727000) (lf 17114783987) (lf 17114783987))) (node (node (lf 14026924169) (lf 8264916049926136627228) (lf 14026924169) (lf 14026924169)) (node (lf 93696104730989123407855638) (lf 139649654702126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 108861583835156) (lf 53332287348809) (lf 53332287348809)) (lf 3490077)) (node (node (lf 7896026205551489900678) (lf 7527046288075924013086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499741) (lf 117660629778496) (lf 499741) (lf 499741)) (node (lf 1990891) (lf 129756331606096) (lf 1990891) (lf 1990891)) (lf 3342697)) (node (node (lf 1026915284114751620) (lf 810742494416699432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 7969633025762309292040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823949) (lf 134151559610406) (lf 132507057823949) (lf 132507057823949)) (lf 12886237248))) (node (node (node (lf 40134926082057) (lf 7896071238244798824472) (lf 40134926082057) (lf 40134926082057)) (node (lf 1581229) (lf 8855337969871575646252) (lf 1581229) (lf 1581229)) (node (lf 16174948553) (lf 130851279847436) (lf 16174948553) (lf 16174948553)) (lf 16577896665)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 7822320306140008218676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 7674728322658879438870) (lf 14564384969) (lf 14564384969)) (lf 3359023)) (node (node (lf 10330573028832560971784) (lf 6715425577628246376478) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 116561655005256) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 8707610890496253411364) (lf 15906676933) (lf 15906676933)) (lf 3441021)) (node (node (lf 8486322024707295297670) (lf 12080021544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 118756383326216) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144046262788374758) (lf 118759604551736) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 1144024264971190312) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 7231952413996934955016) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057856721) (lf 118760409858116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11610988683) (lf 8855446045267516456984) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864357) (lf 7896017207143898185774) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 127552879132686) (lf 134705007206597) (lf 134705007206597)) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 123155772080156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 9371810780636921724982) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832804045) (lf 114360350015526) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 1302559) (lf 8265006123018195828766) (lf 1302559) (lf 1302559)) (node (lf 12953575609) (lf 8265096220299510841420) (lf 12953575609) (lf 12953575609)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927)) (lf 900806791725080606))) (node (node (node (lf 10000343173) (lf 819738698689347608) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 1144031961552699432) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531337228) (lf 8560181037701221892104) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7852564533) (lf 130855172161606) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 819740897712603164) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 7896107279136445759534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 118757188632596) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 100615582834823) (lf 900806791724859422) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 8855392018564662329398) (lf 1466539) (lf 1466539)) (node (lf 15101296848) (lf 118760409858116) (lf 15101296848) (lf 15101296848)) (lf 3293529)) (node (node (lf 1351717) (lf 131951999451166) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 139654083887216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 8560226090190170095654) (lf 1941613) (lf 1941613)) (lf 963864889196724268))) (node (node (node (lf 4765048839) (lf 8264925054926368129048) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 129751499767816) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 130856380121176) (lf 17114783959) (lf 17114783959))) (node (node (lf 1712269) (lf 7895990175650529263644) (lf 1712269) (lf 1712269)) (node (lf 135802102669491) (lf 8855401021365870575662) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 9003074038853966594068) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 31337759301653) (lf 8264916051025648255006) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 7896161332227578953792) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 129756868477016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457393)) (node (node (lf 30239724216359) (lf 963864884028997672) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 7305577260705321746440) (lf 127008023044231) (lf 127008023044231)) (node (lf 1067481769849749676) (lf 9002893914660080746552) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 13423370312))) (node (node (node (lf 10268778629) (lf 109961363914776) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 8707691942095406694412) (lf 16309199059) (lf 16309199059)) (lf 16577667257)) (node (node (lf 99516071190675) (lf 8265006121918684200988) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272277) (lf 8560181045397803286550) (lf 15101272277) (lf 15101272277)) (lf 3522869)) (node (node (lf 119307280507017) (lf 7822230222052832739358) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575599) (lf 139651399532616) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 8707691955289546227748) (lf 15369543845) (lf 15369543845)) (lf 3359103)) (node (node (lf 31338833174537) (lf 900819985864507432) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 1114120) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144046262788341934) (lf 129754720993336) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 6420178589958019465240) (lf 1597575) (lf 1597575)) (node (lf 15771984011) (lf 1008918473160097832) (lf 15771984011) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 8707691939896383438856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990771) (lf 130855037943876) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835723) (lf 6346391615862070296604) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 7379517380278345973806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 8707601871202370748430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204243271870)) (node (node (lf 7822230220957885309060) (lf 8265096193911231774748) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864792845495992472) (lf 8265042165009354391606) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794711) (lf 130853024677926) (lf 794711) (lf 794711)) (lf 3293509)) (node (node (lf 10671538318) (lf 7896107270340352737310) (lf 10671538318) (lf 10671538318)) (node (lf 565315) (lf 8855446073854818779212) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 7674674288259443916838) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1080953531370700830))) (node (node (node (lf 11074117765) (lf 1080947480969150488) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 7379481350381815316524) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 108860778528776) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662517) (lf 8781623070961850581072) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 954848888546983964) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 7896125293534955274286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 8707601874500905631764) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244301)) (node (node (lf 118208171532435) (lf 963857187447570462) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 9372026953419035902006) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 1605700) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 8855392005370522796062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 9371954912317672259668) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584194637) (lf 8781623047872106397734) (lf 7584194637) (lf 7584194637)) (lf 13087653934))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (node (lf 16040452239) (lf 8265006130714777223212) (lf 16040452239) (lf 16040452239)) (node (lf 1513271053890756680) (lf 5534689831825006821388) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577650871) (lf 130857453863016) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 7084360458003596869660) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7379517383576880857140) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438467608) (lf 118757322850326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162407)) (node (node (lf 48932092846103) (lf 7379481342685233922078) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1900648) (lf 7852630117) (lf 7852630117)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 918829986595848232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 82472499068936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 8707755016679445807160) (lf 69826572574823) (lf 69826572574823)) (lf 13691543628))) (node (node (node (lf 1006739467) (lf 9371846792941266337816) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 117659287601196) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 8707745985290935238668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 15638143161)) (node (node (lf 117110136283283) (lf 7822320292945868685340) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772715033) (lf 123157382692916) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 127553416003606) (lf 14564368537) (lf 14564368537)) (lf 3277113)) (node (node (lf 972861642219094152) (lf 9371756724247253647390) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292319) (lf 9371900862525073948744) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 8707745998485074772004) (lf 7986864231) (lf 7986864231)) (lf 10939990040)) (node (node (lf 57728185999397) (lf 1080963973643681832) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 8707601867903835865096) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946257) (lf 7969885260326791331908) (lf 62129856946257) (lf 62129856946257)) (lf 17046683715)))) (node (node (node (node (lf 1597587) (lf 7526983234382605828120) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 15033172008) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 7674728314962298044424) (lf 13758980235) (lf 13758980235)) (node (lf 16443662515) (lf 9002947965552190685254) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611119757) (lf 7526983236581629083676) (lf 11611119757) (lf 11611119757)) (node (lf 134702322573461) (lf 8855256906177794457646) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 107761669537806) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 47832447000599) (lf 8855446047466539712540) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 8265060179407863906358) (lf 516139) (lf 516139)) (node (lf 712735) (lf 114361557975096) (lf 712735) (lf 712735)) (lf 3178833)) (node (node (lf 303139) (lf 112160789856286) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 101166210285606) (lf 15638241481) (lf 15638241481)) (lf 109962102112296))) (node (node (node (lf 13221798021) (lf 7822194189957278826520) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 8264925065921484406828) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8560262102494514708488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1103514964915290292) (lf 8781713142954398154832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 783713206178758790) (lf 7379472334386467536924) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 116559910174766) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 7674728321559367811092) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 6420241643651337650206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 112163071557696) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351)) (lf 3228003)) (node (node (lf 125906229502117) (lf 9371909846634584522782) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 9372026971011221946454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 127554489745446) (lf 7315497005) (lf 7315497005)) (lf 1080962877555081268))) (node (node (node (lf 13355901063) (lf 8264961083723387158552) (lf 13355901063) (lf 13355901063)) (node (lf 12953444525) (lf 109962706092076) (lf 12953444525) (lf 12953444525)) (node (lf 15101206733) (lf 108861046964236) (lf 15101206733) (lf 15101206733)) (lf 140204310323383)) (node (node (lf 945853788350218387) (lf 7896017197248293535772) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7010591510958326464662) (lf 105565196386356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 90170020102166) (lf 119311441764505) (lf 119311441764505)) (lf 3391789)) (node (node (lf 48932092846089) (lf 7895990176750040891422) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 112163608428616) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 1998964) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 819750800901554310) (lf 1080959575597105192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 101164197019656) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735783) (lf 9002947957855609290808) (lf 140203907735783) (lf 140203907735783)) (lf 963882481382768716))) (node (node (node (lf 11476787339) (lf 9371864807339775852568) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7896161321232462676012) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 8707836057283482812428) (lf 64327135043605) (lf 64327135043605)) (lf 1108019664322756792)) (node (node (lf 99516071190661) (lf 9371846795140289593372) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953443865) (lf 8855401024664405458996) (lf 35737953443865) (lf 35737953443865)) (node (lf 8265118743802991411352) (lf 107763145932836) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3473723)) (node (node (lf 1286173) (lf 100066161770526) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 9002902910864219226148) (lf 16040927463) (lf 16040927463)) (lf 918820090991370268)) (node (node (lf 10920940896786378440740) (lf 963875879145439272) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933703852041) (lf 7305658325498614562824) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662171752) (lf 108864805060676) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1144030864524427348))))))
set_option maxRecDepth 524288 in
private def p22805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ee0cf81ba8373067c0dc41d9872e0eaa0d0c1a103b10f261cc83c88d931c3c36447018e6e1cd2359c7010d651a8e39886a28e431cc4397471d8ea21c7236cc7510db11bb63ad86ec8d3f1d9434f46f18ee21bc237fc7570e4100163ae80048a671d0429946fd8e7e14ca191c6ff06451a7e37e8322800b1a7c00246a38d460012792c58907a13bfe0258f249d9f143429542e7873a0b9a15cc39d05711d4e0d38efe836f0e840db404f809e1d4a1cfc39f1d9d3b461cd8ed09d930e6c7644ec380ba3b0a763c5851d8d08660d5821883c306a40f04421873e10820e5c1a7039507260d381c8838b069c0e241c7834e071a1ddc39b07750f061cd83c087af0e741eb4281835a0a0223bc3a108ed070e0d381c29e730d1c34443bd87360ef21dcc39b07710b7602e82dc89671634259425380b2094a76cc3791db13a560308e949d670e6c7594437886e0ef279bc32f065a0b8279ac12300413cce05a80209d4b0a7c1984e9780aa1d7e2c48eac8eb3169c2e442cd859a0cc2206c033081a3c6216ec1a905ba3a923aac1a905ae163c0f040958a260252391c7650e451d1e36d83828e7b018474b41d78342075a1e2c5730789079e02e81a905ba079a35cc07d0a0d165e35987470b2d1916243850689670e7402f84b307ad15de287849687ab160c090c39d00aa0f52001c5770b4a19143aa87590ebe1c0439e86b90a66000c0904f318c16168a37dc7710df60c8a797c34f056d3cb62a385ea9e570e742c1840907a93a4e0d48e92893b195c17244998932140424e43bf87360efa794c51103113c9e29b85ea8877141425a425384a63afa21ac43b086a141a792c5790789191e323854e9d6f169c2f5416b82d63ada791c215066107960d481e49e430dfc0cc4f1f846e08b419843a9872e156423d83a89d4f01847534f1d89be3c6e23684b88bdf0e6c2f74f1982de014403a42e78b1a01541eb42e585ca0cac1734f178016001c09f4f15800e05021e8c39d07a10ae602d83d4856b0ae419382b49d2701847494f13825a12e2522c33b068a2912788c147195a056c690414782b2057c6574143828e004c0a14f0f8ca23b02786cf0d1e1e340c0fa8d229e1f07e40fd8cfc9e1b2fa45ef81f717b53c2e6af8d09052632d2784c1a7006e070a783cf07195e34840a78cd69e0f3c1c656815719493c1e0ae815119a93c1606a810c9e07118c2e8c4f90a6113b628484ed0a55025600c8095152d17362e885370b993c063b486e38ea21b8a77fc56f03950b4e192819a859f0b4c16783309dfb0dd416f4efb81aa050277cc5350a6e17a23a3c7010e8d3bde1388ee986463ba43b04e7f9cfe141a0f3c58f03cd3bd61cd85090a160f02779c1ab041e0082357c0470d5d3bc600a854e8ea715f41e2474b8b1617aa1e2c399078901160118044878f0e6402783c68e3f1d2c3a946cf807a043a256c1a90b16153a0dbc0dd095a11da022c19f07d207ac02281b70d6301a4367875f0d611c6e770871e8d5f0e641e280690e361d743574eef89023bb63b387258eb61c92775c39b081a00cc1df4ee98ee21bea773c19f1d1606ea772c35b07093b8e19d8686874f0e5c1d34ee18eba1c6a76fc19f036d1bce1a086868c3b187428346d78dae1d743794edd86fe1a6a735c3771cd53b6e28783ad087d3b6633086989daf0dcc7664ed586b63ac2769c3450b7e1a2a731c5b71cc5045e1b9869a8223044400581169da300f41dd4ecf8b5210821ecc05f07b13b3632386988d7b1d6c35e43d9873a12cc2c683d89d970df434e4ec98ac60ee2763c5650b45078e0d481e29d8706a47614ec5835216440f14ec385aa0792760c3790d2d123e30685ec8913122424785069d7f06a42c281e29d7b143c2214ebb8c7a19fa75cc27905c1044e01e81129d630cec1c446f59d621bd275bc0d502891bde3a586f683bf06a40ef4eb588da141a202c4050da93ace2b7803f07791c5e39887169d631d7c3674eaf880e1b562c18eac8d4b1a9436a472d8e961cb21e9c39d07a53ab61ce83d49d4f0e747534eab8a3629e2754c1e70b16163c34e4ea78b220f52752c58f03c93a8e06a813e9d430d4c1c54e9f820e03d40104e9d81e20404010438b8a220e2a74dc50f09293a661ce83d89d2f0e742c883d89d2b06a42c881e68d6f1d5c35b46ef8a1610fa356c6ad0ddd3a4e2c881e48dbf1d9436f4e918d961cca747c5131d1b0d340c64e8b8e2e1cc436940ab8a2602aa744c5a70b953a1e376875b0ecd1d8e29a85370bcd1d3e1c6876a8d4f1d8c2dc86a70e9a1812354c6a90e9d3a161a18e7485d30ba4197825c9d0706ac0d683309d031b5c3ae87108db71c14360c7650d811a86738838484171a8436d820a9cff03740cc46eb8eca1baa73ec39f0742141a3b7c76f0c0939ee0708627092d39e61ce858900be0f5273bc5b9044d39d62dc868a9ce708341a783309ce31b2c3824e6f86a203ec0c54a97831a06241a88112858f0d6c1ac8a968497092c19082c69cdb040c0be4e6b825606622f7c56b077d17b62f6853f0bdd39a61c2870d8d5a1c3239dc6a10e7614ca374c7510dd11b9e3b886e69ccf03540104e6588da125a731c6010d161dbe3a686cb8eca1d8a363c7710d951aae3b8876e815702ac1a9818c871b1aac363438b81fa062a18cc38d06320e2a730c3390301397e17a83590715) (q (ReplayFast.packedGroup 6 0x157602b80be874f157401683a69dbf00b42ae8ede9de3005c77843a7874e3a2c76f505f8aa60e9a11dc0370475416e303905aa0bb02fc069505b8b16095475b50418c221614820423b8ad208ec0e34f698c22157c7b45059821e0ada82bc451155541562c385eaa0a7168c29fc53f0b951ac62ae802d0d623b7a828c05d05aa077a827c0871199413600380bea0970d1c3454ec580c23b12824c7050705411e11190458dc61c22821c5891d6d41062af85a29ddb0c34099865705c515560748eec88a7157c22985a2839700ec0e54047808e1552782c03d1e09173e29f85cea07f183c2d142a78ada0a9a81ecee7074d292e2db8a4aa0770d741c342a7854e071281cc087030540de2e185c70a9d40d62d48506a067144404085069ebb042c7ae42ad826e04ec01041cb855a072a818c377027a0662209c41b0826160c74c502f86ee04ac0ca502d825a065a18dc12d033108a61bb813903290896114831b044940ae7018c3b07c63872776c6310d1a3bb481444ab8956141a814c4c50909409e2778530a04b03ec15a502397ee36240f98d66839715b40e5502186fa407e327869881fb03f47944fff86a23ffa80ec56b0cf140662f09018a0071984801501b826205ea80cc37d0d35405e0508188a02b13ec7e2501389ca14aa808c373061d403e3738244a01b163c0f0500b862a3faa187c349061e0e4a804c05903bd401e10285bb010e089a802c205039e091a77ecefd0ecd400e09982e2a0030dcc1c94fff81f6061a7f2c5b91fd21a2a310c3431f5618c4364876d1fc9036606c862108ed1b7637d86dd04453ff618883929ff701740ef4ff98ad207127fbc6510d313fd60e782449fe70d347d94ff19fca1d3c0c24fef88ba1d427d0c5091f413fb607081869fd70d341c94fe9840a1d843b486e70dc61aa4123822303da17fa372c6e5071a0612747c0a11d1d3f9e10282269fcb16fc34646e18dda1b827f1c6311d0d3f8627d85309fbf13bc7e24efd8e4a12120edc1db1df93e6622f8f989fbb0d0431886889fb7176c7314fd986a6027c0c380ed01f23e5c281806b00423bcc06280829faf117c7a74fd585f20e127e9c27905653f462b383be9f9f1a843444fcd870a3f2e738868a9f93040c24b4e8786823a1c3444fc38b160782393c3531f851ab623880de85371c9c356829a9f8f1b243934fc588d214c27e1c50d1f2d1a163b786849f830c541c94fbf88da12da7dec09f030d3eee298842f88d210ba7dcc0e105693ede08182b29f6b16e474286e99e02088a191c271039e0c8c37482469f670db418583929f4f0dec7d34fb18b1a0f42217c267085d3e4607281809d0f3a1c14c4c779e2e3c625e1c46d092510be217834908be2f0c2848c7f18ee2e2263fc109031531de5e1850918ee12fc2964c7788be2f0c06785cd09de29ec2df8f9118fd2f0e22f8b8908be119421785cd062203440678f9317422f0c2df8a7a97872db453d89111f2228841d28bc31d6631da7d7c4e30a593eb62868f3e9f3709c437d442f94f6117c23284491f462db45c489111f222be42df842f1f522e82217c3a51f563e6c2174fab867a021c07581849f5313bc7d24fa7817a066a7d2c5090a593e8e286834d019e06327d0c4d90a591d8e3b18f7c9f3f16140f04f9d8d7605827cdc71d0d893e6621085069f2f027c0c646bb8d821aea634c03b03852f0e04385bf178631a40fa8c6e9f2b15940e24f938a1a3a327c8ca7b1712021c4884f8f838a070c29a800703c53e36286818c9f17017c1e94f898aca35f601881c6881310246be46f59ede0a3c37a4f87805a3dbc74583a89ccf015c7334f8580b61d7a152c2a50221096e02c825a8e8b1d142ccc5750b313cb62a08f2c9f0718242d14f81806e071a7bfc56d03893df62bf85a29eeb15bc7ba41c9800e072230fc61f05013dee01d856d055a07227bcc0390775165e2b7803f078115562b983ef004615542cb4f778b5608627bac03f077d165e2cb8068891b12a42834437891a3b42205c563081610da73bc03d1ced10de01c8436880b01842024f6f851e3dba7b9c05f0da93dc62ae83a6880f160c2034f6f8ab606e27b6c6130816168a7b5c41d0b593da62c185a29ecf09e417146f58dea0c02203c40705713d9613c837505c53d8e05184409ec3049c06f4f5f8aca071a7aec63d09313d6e2b781c8882310447acc6130b453d5e2b781c69eab00c40e14f2b80aa3caa799c0fb06a2111e289818a8883110428184468e7f03547998efa84b7096c39f464586ee0b8a245c48b0c893d4e13c82ae9ea3163c0f1471b86920ac2248c4910781114e29f85c8809f013c38d84529e9f142c2944f4d865206327a5c5891d313d261bf819a9e8f142c21e4f4581ee037a7a1c97b132e046c58a497b823e04744bd4f418066158c1de4f3f869a062a79ec27b01bd3cee49982f912d93cc613f80de887f1254282843e9d53014c3a04e77892217ba6c1c05507a535f602a87309af7107c04142e986ea0ba222bc71b08ad186e341861b0d011dc62b383bc8ecb0234010475d86ee066a3adc50d06a206323abc50d03111d46285852e8e6b1cd46bd83e71b051d0612a873f8b16078a39bc7371af60f746ba473787e20f946b9473587fa0f946be45918b220f5a398c58307ad1cbe0d48ea88e1f0d1473b4437873610da1d5c57f1e61) (ReplayFast.packedGroup 6 0x15142a585e6a2eb18c40748e86a2e70bc414a5171a0622d5a8b7c1811e7211be070846ea2db0d04843516ba2b21d3c7ee516985f61d1c7c8429185221c12875c29121d5459e5d68ac30bb62eaa8b2c5350bd1458e26e8f1aa2c30d641af8b34a1cf40bc41a4f3786f2439a323c32705c506761bb819c88df189c896416382c61b0a148c34705210966238846f050101fe12c807e80b340bc09580590c8d09361278f368493093418f8248a2bf195c099849d1d8a44728aec5af08810a4636086cb03020a4479c45e38c7218d42f1429385263ce28adc60b1db9456619f80eb0301455e0758fe2a2ab0d641c34f5b807e3d6a8a9c08508812b6e8a98adb05f22c2a8a9c2ef05e62b828a8c6390a9d44968928d228bcb0cdc11145e38bc617928a7c337044d4536003810ea2970acc01d82b082170edc0858e9a8937143c222850509353e061a88f80a29313f420d40318ada00c41574f8181f63e047ff485f90be2c2c43482f71401451e17b8cd4a28b09547874b978b7e2e5a7dcc6271f71414e2af9052a2873d5c2205141823e046c4dd44db89b611b41d68e9a8adb0abc2b681c6a0ff09e431d863720fd44fe23684db0a1e0eb4249513d827204d40104f778a1e44b275ac50f1d6901fe03f8f76a2770cdc1c441638d7a058a87ac37721e944e631e851122713e062b68f81055d3fde1bc8ff68adb0abc2b682b285c30ddc1704f019e021a32101c2b1066206bc1018222a273042489651378b6e1a3289ac02f021d44ce85d822685870da437382c2a2630d7c1c450d7a1ae0882897c205044144b626e8e64a1af038486b512b9ce20e22602ce711e7110f6287843c833b04f40ce41cd8232073488c405980b20b8a5fec36706d2270a5f8cbfd17e207dc6025115a2323d441715111a2222f7c68581f31a451aee2bf911482cf1aec0b351298672449e0738180a24b07b468541db825e076a891c0e7205144861b8839288e70cac1c9427d88e6192431b827c857f346415f8d28a23f3b0c8518194a23b13ac25d511b87c230aa88cc27905bd44260429108a22f066402b819aa22b160434e50efa1de303202cc58f00b1444e23b850697bb2f740fa81ef19f52f765ee8bdb83d22f6a888d11103e207bc5f451119a2607ec5ee4f9d868e3e740c0429d853a0cc2887c4eb21e144366cf8c0d03ea35a2885c1f719f544261c69076a20f0bdc685510584f2194417051038b6e2d02880c051028943fe7e1900d0d2d43f602981e4a1f7194483150f988f6374287bc3a3090543d632b813d05c543ce214868aa1e3403474a81df00ba12ea877cbfb03da312a32fc0e10cbd43b609d8196848b091419082c490bf217c17f82f513e9217e42f82f3106943ae3828ed484973b7483181990336174c3208119015e092a874c33b0d11439e330869ca1cb17b46ae50e38c7a040c15a50e18b0e198a21ccedd0bba10e286fc08504791cbe1bf872ea1bb0cb411e417182e2066286dc5010a0a111286cc4fd02f1435e0d782b4a1ab1c141c450d3835a429a12bc37d1dba095c0cd50d18e9e41da02cc05903c5433e1088330837f0d3c0df863b05610b0e1618246a19b0cac19282b29e6b04a479a50cb8b72081411150c9a1720602863c63b0569431609186aca187021475e50c18d961a2a85ec347217a060285fc1bd01fe0ad2679cdb319e60af46f050bd8e9e3ce285dc6e30d89403e1ad8ed5040a403c3814ecd81e6041401044ad86f209e42d08ecd1e1e194484486811db217742ef906305c20b8c27e8ef1095a007c0a050b98db60e2285bc2b51eae126285ac35b06ba2582397c72f00b2066a793c5351e4d42ce2c590b180ba078a857cb2505e6287a856c32f06520ac273fc0ef00412cc60cc8e7f0289189642f8b31023a261213ec27d0c4942ae15882b30076071a538c5b914e13b2e3278ecaa1533c3450f50a784f60082844c63b0cf5322e28783ad2112124a32fc627056d196e32f865a9913322c64481ed191d42961ae8359130900de01b8f5ea13f0d6c84f50a380b20792850c6db0631427e1ac8a9c8cab195415b509d8032051284dc5b71ab5426602981dea12f01fc10c5095a0c6415476e509386fe1a722f2c5e50a9d196e32d854ea0df1444837509184223daa841c4f32105423e1ac86a0a11b174c76e508b86f6097263fc35118fd4226282843ca10f16dc345508582061262841c3ad0931420617f8318a0ff153c32581dd05c141f62dc8d5a8cab0cbc11e464b8c9619542a74d9985e6073c6cc464584f2191283dc35103153ed61a38fb4a0f30cec7e6409580120252801c379200515561a085549f230cfc7c84f6d8ac63db2023c1f9008d082e0d1820aa0730d0c81c5077868e060a7b8c02d1ee13e5e1a98f9698ff144463f507586e2066a379c6a10de50a7e1a6838a81af0a7c06b44918ad612427abc03f1ead3d062078f408b2301842c84753807e1d4a839c371063513c6278852ca0e30e1c36d9038a0df062c0c6807b1d3d41b6073906b868e060222ec50b08ba14a2834c09f1ffd419e05080fca0cb194417145e18bc23b72161c6ab0d260b0c37d506386fe1a627e4c63d1f91191e095837705bd187e289818c88730dfc76e86990bbe191a219c37f03390b2e21984390a0d0b26165831d0591035e06b861e892300f42485061881e0f52821c6072085))) (q (ReplayFast.packedGroup 6 0x133443a4a1b8372158c2af85650cda29ac50d8e5d139e313a51bc0cb0881286e5358a1b0372158c2af85650b3e154433686650cd616e451b4dc7805a07a48f78dc70da611ec38b81d8a3df06ec0f4828f1b8d29868f38dad03d2376a51bc42304ce3f5c5098a7904c628dc22891e901a2477251bca3714c213045314a37946e195c8788a4d039e34628f5c50f09253b9e016847b051e3b9a8f4d1e907f23f066bc81f51ba129ae5358fc0a3d330a45fd8c1b07be07a461b8ec5181929ae2dc85b714d547766808e071c8a4534016847b1dcf3b9c0ec514d9a0239141478de094d7099c5354fc18abe356a7c3cf511d1737bc6c781e91b8539766c781f51bdd33362c886571d25286e0dc85650cda19ac50d8bc39bce361c0fa8c449437361c6f381e91b72014c1318f5084bf097c50ccc45139f032c06884409067361c0fa8de684bf36140fa8de28373158c2af859d0aca167c29b866d0cca1604335825f1fae06e22f4c013229906e633585810cca19b429b859f0aca16742af856304be0e042a885e9037220cc2dc8a19139e133413389c8939f0e0441985b91432099c4e489cd098e143c5e189ce8373108c7078e510372279250cc26713a106e623c8e0f0c6211fc6f38d8708460e0401681b90da21b4c37b87171ee20c0c0a58ccd142a3114017807500263a3c0874a1587c6054c71384b319e917a633585810cca19b429b859f0aca16742af856304be283451885e9142628a4728863123e627b2509c50f0926141421e80cf088927966c38e511bce00b47b789d79d1607622f4c4cd098e28a48f48a2c84bf097c4f28a0d146217a426984c7106e275c51645e993ca17a472685bf04ce274a4f2c5e90b6e39342db83811067396c6f78d8f1c2a0a3c0168f8707be3dbc71686d109661bdc67c8157060517a65028a170bd2134c2638833142a275e839864f23b917a650c8e4d0b72099c4e5434b9c9a11ec70a425fa3e23e948fa91eb23de279450c8a130c62396c2dc89cb0696097c7e089d706e6286c2f485db1cb947be7f08fa523d647bc51489e90b6e37bc6c7828f1cb547be1d291ef085d47d6506909b140947c68f88a0d140a16dc7268e151bde363c7c38e5aa3e70d248e88392a3e33e9450891f1213628a28f8c3a51c1e134441b91ef8b6e38528f6c8371452132c284849308da28b28f5d1d1061d47a62878bc2a3cf36041ef8d788de70cd42dc86f29ccb142426c8e64a3cb0cec2dc8fcb2275160e2c183d0a20b3f743188efc839307840ef8535039143161849104895b0c2425640f181e24312278c50909e12a560118d0086470d84191473f80ae1cfa1b2c3651529476619c91d895430d7c1ad83591541478e8e08d6d23c330841f98c3ea3bf0d0c0c151dd8a32146c49e4bf5837a2fd2860c33b2181438e18990e2a3b7004400380aca3b31d1c0c14f6181de3d828ebc5190a36145c4df51d58e9e3b4a6eac05d1df5304660783e1182137366e683e31ba9195632a83baa0931a2c365835f2091470e8e08c21238630fa8e9c5050a06125a8e8c32b064a0ac28e7c0fb02f947362158c609afb13f420c43af882a0e6c1d7854e88e311c46be51cb87f638028e4cf75046611028e3cecd0315471619c8182a383470470483e31c45470e1f08c2ca3830fbc1fd8df6a2630cec8984f6188ea3d828dfceb307723b442b582b4a37b15842b282b0a37346e41dd51bb86be44aa32ac03f0ca941c61a19070a3730d440828039030d15b6087856ca36f0c4c0be404797ca351469c80471a0146d61de800d0a9d3d1604e80209afb09ec7a245698ad235f27b0c27b1ec1173e29a85cea3670d741c45125a24a33f28d8cd151aa607b468251afa1260dfc25981989cff0c9434e4d9b806a39fa6b6ce1b1c660fbc61c4d658ace0ee26b1c32b064a0ada5fac0ff00812fc65fa8d651ac607b40fc8bf09acb2fd40fd81f117e1358e5f981f31ac52fd65fa8d6503d207d45f84d659b3607ac60a4bf59ada35940f78bf48cab0d3c01c803d0ca946b61ad912aa3570d44853ce83214e0cc28d4ce71063144ae19d912b21d1187e050861ea34f1b2c76951a58a02037a84ec011213945462888f9683230d9c0c846358c6a45428d1d0390db644ea8d0c35f06ba270a8cfc3250d313f962ed83431fc946767ab8ff923373c2422046c789ee3a740be424194620bf444741918d8e1bc437d819104820b128ccc27122fd465e7848c69030d1b863708294a2832bdc53c81b1143d18968a08624a32b14440c6519385b60cc2881d10316b52b6e56d89f513d60bb45005121814a3c7e07c81868c470dfc87d901f02890b6e16d862282d7418c1a6912106fe066416c91171e923b74311833100fe3c7c0c3901f02d546461498d08a31f0a04198462381b6188c140417583be426402e8174814f144c07c80a6a31b0cec1768fdd231739c47724fb78c7a3eda8c4c7611d09461e0d88d088bff06c453c4299866a0a622bac5750af617fa053c0a70311461654882ed1539460e19d868aa30303a4814517f840a0cf434f517d85e20a625cbc6cb210d0a2636f869f0512088a142c205068a1b7c34f8285219529c65cb85b714e12e5e5cb8a86a2f7147c515517985f642847c85141a2822212149c293030145de00583baa2c7193c8b14f1d86c23e6a330c6611e390a5e13882968bcf) (q (ReplayFast.packedGroup 6 0x14745348b770b720d2a084c1b90b3a167c08481b5141a2cf41798b190cae19441d4cb790a3a2e020dac5631a6e042433685650cca167c2b183a90e3606d41f883df07f211ec3968c3517f2273c0f486571d26302a396c72d00a601546d581e91afd1cb636a80d11c3d16462858fae836b06d4332866d0aca19ac2c0859f02121c6c396865704f20ac42c88e27178620ce1ee80d11c711cb66c38bc303d243f46dc471b8b3a288238ace2709663a4c67a82bd1b710ea60da85630b3a1594332866b0e5a0fc41ef83f90e2a28a487183a88e2b19ac332866d0b3e15942ce8563037206d4084871505e620cc59790e30e3520ce332866d0b3e15940da865704f20ac42c88e2101a230da396c66b0cca19b42cf85650b3a158c0dc81b502121c5439690e314520bcc59786570ca22ecc28e8bb88e5b19ac332866d0b3e15942ce855f0ac606e40da81090e2a1544396871b0cae09e40df883305fe21146078e4d043e2f0c0658c809067274c72685bf13c91cb617982f5106d1c6e4fb82ff10c11c568e88a0316a6438c7ae886b00ce0bdc586865716b2132c622807500a2014c88c4109887a199433685630cd6167c2ce81b91bce2cf40848b7509ab43e46f9443d8cda167c2b1866b18010ea641b91ed09a628c2084c66b0ac606d47ae86650cda159415a810921c6167c2ce8de71ba20cec15a80e1087a23f41d49155088b1b6c83543a987522c6432b8b78887b0f7c1fc8ddb1836015403a43a98a3a0ea43288b19099621821d4cb810996224a0dac59d037206d457189ed07520bcc56e86570ca22bfc28e8b04875319ac3328563075221642ce859f036a2bb4336855f1bce37441f883f91bde37845418c1b019a2bcc2878444875316740da89ed03722b8c335866d0b3e15942af856315fa0ea421e90f91bcd10f657e8aed05e62b7432b8aff0986383c4198a1914350ea62ce859f036a2bb44f681b915c619ac33283a905e62b7432b8d7715fd0ea62ce859f036a28dc57641b58cd61994336859f0aca16742b181b9087a283459e82f9036a2dd43188df2836b0be46f9847905f2379c5358d71036a0ea438a872d0e362e4428c84d48e37145c7d28b7c887b19ac332866d0b3a157c2b181b90e3628d4639843d0cda15942b1866b0b3e29ac2c08c710cd616740dc82ef051e2c3432b8c0e94d737441478d78887b10f41778b0d0cae2d6472884c71f4a2d6a21ec8591bce29ac6e78b4307f2143c21e8c19019a1112639c66b0cda167c2b18a3505f230066f38581180128d633585630cda167c2ce81b90b02280c51a8d8513ee0bb46394d858cd619b42cf85630b02195c607828f18e7379c600cc011ba1303e2b185651b0e35e48f383f908122fea51ac59d0372280c51b82ed13ee195c3288a2d0a3a28d251bc5630cda1994607471b8cd61994336859d0ac606e438d8a03145218c451b89f705da303e6e7866b0cda379c1ef83f9181d28de32b8d7714591c6e33586650cda167c2ce85630372160451b8c7316a618c438d82ef161a195c5ac8d778986394238dcde707be0fe46ec81210e3531ce33586650cda16742b181b90b3e28dc2c082f918e3379c600c3df07f23002607c6650cda167c2c08dd902423062600cc1b0242376a51bca3716a60be46e84a838856306c6f080cd18e529ae6f68de51b9e0fc41fc842b1bbe30640668c70946f18c47078dcf09860be41778b590cae2c3250dcafd074a2bca2c8c325064e12cc2c882de8e37303c23d8c18848307a460041b98372158c2af859d0aca167c33686650b0219ac50d82410e3611e45418a371f7635dc6c284d114d536166f38d8703d236e4029826303c535de13380d100d6098c0658f51088229c42668de71b0e07a46dc4a378cd61994336859f0aca16742af85630372286c120871b150603441338a670b7e28dc5b14a839786099c5418fbb14e213346bb4a8384ce2f0c23c8e8f1fae36145be8a8709a229ac0bd91f309662c0454181b117f5361626688fd23e645ac576471b8482286c0dc85630abe16742b2859f0cda1994335871b1786099c6c2881316ea3f5c5da84c71766193c28c8bb89b0b2f0c1338263142647a46bbcb630b7e299a6b9cfc118512e465c0864f16f12a0e1fc83ed1b9207d46b949cf939e2fec0f48c1a939f4434614859107be30da38dc2411436158c2af859d0aca167c29e853b0cda1994335871b01a2273c541853117691c6e1208a1b0372158c2af859d0aca167c29e853b0cda199433589cf15062dd444584d31bce0bdc17e8b2f15fa09e438d4a83893200bc03a8013019647cc086834d2329273e068806b04ce031406584411026126474e885901060cb4194839290b31414281849290272a0c2df8b908483286c0dc85630abe16742b2859f0cda1994335824086970d2c72d425f90fa211404388128483099c12f91f3048247c442c89cf1bc621d46c28d7707f22fda42ccaed10b2019c72e8c449bc7273c0d88844939f397417e8de2848347cc131826701a214c44e78def048238d417e887d108a21d40d8844b1a0138d65798aed10b2112c2698e348483090458049cf80d63e1a12fc25f139e47c60bd82dd23df47bc5fb8c1703d2301a8f7d1ef03ea07bc6b351ef9ade07ac6ce425f94263f5c12f8a6b23de034472e51ef8882032c72ecbeb02be3492535c88b111e) (ReplayFast.packedGroup 6 0x30da011c3db005a19942c0866b0b46008c0078007001a014c01e803300c233340f181e502ae192c3078609042a3dac2d691d31d91018633580550046014c01e80330cca19b401f80070b0201847b68147056a0f6c0ab83c309660f5c0bc8657105a20bc8a6871507fe314c1478bfa82af055c0af8e2707d238e20afc3ed07fe38820abcc45187a0f9461b4147828e31140ae8bd480c344340f78bda80a7008c003858107b619ac0298ead00c238846ff83f11c4d014e016858107b63d62026c28d051e334a011c02d0b020f6c2d1866b00a6008c309804c82a737fc1fc8e26809b01346148c4507e230f2026c04d07fe0fe4703404d9c1e0fd471c40238cd61604332802d00aa014c1e383db0b460efc1de850f009a31147288e27080a12cc6dc8cf503de054c15e861102ae11240ec81a11b0e008c37a404d87b600b4335858100aa014c1e3804d07fe057c0abc02d077e0ef428785810b46015433686651eda18447108e4503b212cc20281a119e636cc54a8d0103de1bd2026c02d077e0ef428785810b4601543328c53186e10142598c0d17b2055c02682bd1eda3da430581d918a206842bd8bfb051e07a418086d703ad0f1e1ed85a303760ef41e383e507da3db461e43c7988a0fa42308e38837706ec62283e31c1d06ee1ef83ed1851014e3358053037635441ef8d3680c3018470783dd1c7101861e183e500c10e9e0508440837716041ed81211a85014e016858107b6168c1df83bd0a1e06ec065846104d2014c30881d880a71994718802d0b02168c1de8461077e0e6c02a8f89074e0f1c0f480531b590f1e147855b18f600a428784791ede1b4438f86330c2e0f1c8718075002a3bc481b841d08850f1e3ce89c7206e087c71643a7a0c236020ddc1bb074e0f942058d4a874f19ac6a841bb87b600b41de84230b02168c2f980550cca19ac1d38e5119020eac3088e4f1c9a16942ab83c70b821d2435281bb1b0e09a47c441bb80520a3c0dd43c78436087c7c48d86874f0f6c1f2802d077a16042d184611a95014e02982651ea10766016858108863ec436a841d0c923bc20d0c2331ead067e1198036821315f41e340558cda34a2016c563036a0094016805502120344030410987e203361f28dfe80c3381c1ef8e2080ab1604012859f024100b601283a7005a19ac713402d8cd6158c0da80251066383a012c5630cd600b4707866b005a3114335866d0b3e06d40168de700aa1594332802507c6361c50a8e510dea0aec38a402d80aa06d408485630abe15942cf85510cda19940168c4f07f23852016c02d07da0fe46e8815f1bfe38646bc84b3004633ac37a82bb057a3a4c6d3402d8b7216dc5fd8c53185211ec76f802d13ad01560da85630aca167c33685810cd610f402a8d7317860fe41ef89cf17f6195c0f4910d186e01840f240558cd619942af856300aa383c1cb843d021215942a885811b0e3944726819f03d200b414785b70b6216e46dc81bb1d5243f436686d31c9e195c38b840903b2389c31485790e75015621e81090ac615942a8866d0cca160426a85b900aa38646bc8a6b03d2369c12980cb1d520b7487e8c9f18f2385c6758657009200a420481bb1bfe1b3425185791dc20f2202ac10909aa16e42db843d036a158c2b2859f0aa219b433285810cd60fc41ef91dd0b26195c87e8a611b8e35a42598055019a101c3af81b918d6326466f804d1b2200ac15e82430af6076474081a08b270f7c2a88409181e3b9c71844d5836a158c2af85650cda160470a8e8b07be014c0f28e2d0cae102221ec43d03690f565ee8cfd1a1607ac5ef43a78b3e0f520e9c1f5189d06e66bc8d9308f6361a0dac1090372158c2af85650b3e154433686650b0219ac2c981b5167213540e989e30c060bcc56b41d389aa1994336859f0aca157c2b181b902122ce419d85510c820e9c17c81d31ba237cc6f78d7106be0e5c31585b70b62067c7ea8f710e061c44355873b0bae1a4a1d3c9ef05da37446f78d710b6e16e41d341d389aa04242c086650cda167c2b2855f0ac606e459c855105f237446f98def1ae20e5c31585b70b62067c7b887111dc21cec3e98d9f03a61f4424f871a8fa7428c749900d1936376c12a8eff1be11f460f5857d183610246ed44d5821219ac2c086650cda167c2b2855f0ac606e42c981b51672194457287d1141e0be46f38def09aa16dc5bb8a1316c91f462c986410cca19b42a8859f0aca157c2b181090cd616040dc81b51672195c572833b06be147450587d10fa60be47ea8dd11be637bc6b887030c5616dc2d886ab1ee21a4c38885d70e75216e2908996906f18c489541b5836a2ce2396cfa70bd506d61418551036a180c396883705fe216c32b865110e6147443b483793de195c3288a0b0a3a283a396c2f305ea20c2301cdd11bde35c42db85b9005a40f20dac2b501c2474481290e3036a0d6430186c586764322301c8b311ee0bcc26a8de6836b06d430186c50b721cb445f88e504f206fa396ce610d821c1489885170e371c6c32b865116f51c6e58a864f16351b1619d868b06961dac47b838d1cc1180e58b8b7304f20d2c0df85b914c906d60da8657162506d60da8b150ca209e45bd81bf06be479453141b5836a1944472869b0ba641ac19d86c50d921aa43b68603210e11247a78b10836b14e43318279037e)))) (q (q (ReplayFast.packedGroup 6 0x1f5e13882ed22ad1e1650187050d960cec27d90150f0a1efc8438fd70f711e1638286c10f0a1b2c19d81a723211e1680a87050d963f743c2878106761c9c83387fb210e1f5a3fdc7b11da61f823c2c7050d960cec3c287fd0a1a421c28f87db0ff6117c8094b3786fa17aa58ccfdd1ce2003a58ac54b00363e62588cb11162a330c1fa8cbc962b0f8c1f48cbe96232f3c5e683dd17a11276099849c961b13e42af4aff89c63f1257ec00d003a06b40d382b1055e18f40874af384861ed232dc65b1d812bb608e8a2c95c7128c8f1857b15bb0e5460e416382c641aa56bc4bd1d66438a525c011000e292a54ac35b23452a0e1af835b166e095c54f4a6b86ba298e2df8a3694c313ec0664a4b915a02e40cb4a47816a000a01ac34d0a1a3e3401a818a8cbb11d409b84b88cb3197432c854e806b051c01a9074946f0cec7e583888b830ce42e08556892f1b04365916e8927125c7828492946b0d7c50dc33522d128662868fae87431b04365906b1cf61a2211cc0eb074108be1178239066101b6038806d004101ee32b8133223900d603d8035000528560cd8325031915a67ab85690881187602d83d289131874244863e942711043a98d0094070cec8d949f788da075a4f6c50b08be14ba001c0031ccd27a600191b493cb000c8e349e38006434a363c0030d8d275e00190a6939f000c8d549c78006366a472c0031d9918d60018634917f000c89e48ad80063cd2435c00320fd178e00185e28873000c21c465b8006196a430c00320dd192e001864a855b000c156483380063a72417c0031d3d20b60018fd88e7f000c39f47f980063bca2a7c0030a9d0086001802088af193c34a404b87ce115c02547ef80660eea171cf5105c6077a3e9c2ed22a91f463e88a4b148d1f462df85b915e51b6e36d91308f9f45fc38247b7a34e1c123d5cba91582176c5d3428d851a2aaa3cec46d09b2124a3cac347010e3fc2197c32f06520aba012c581004a168a3b2c1b10449024600180911e891d2600180990ec910f666a8bdf029a32b2205c43d0815101e0058f1487930f242038b628e6f108c225840716d91c7e1838f648deb0cd47ea4049817a40ba007c33505f60e1a001c0030fde003c27c80488007000c37a45578672155a38ac36d0e291c6e1828eb88e2f0d0c8934715860a3d9a2d2c5a51a111c466338d07043e356234bc3730d2d1bd628c87f88daf30f40f58db28da70f9c2008c1c8da311a429746cd819e14ba355c0e92209109e62b8427194d185e6148617186d1a96213842518c9185e1f08c4a8b270d6c1c445499a5a47346a34543867205e21cdc219231d0b465cb870482cf0dcc80540038006185c2a485431e920b4476e413f87de307a063c66b20c5005e89380e702cd000e00b80c7073634dc3e785930005005e09f8016803f188c7904017803e005c7fb81450a363c843ca46a186fe407a30bc51b0f2912f631e84f721090e868ac8fc7090904fe80f837f027d0e7630b8dcd182904fe1ce801f002e0e8476c864f027e12f234fce870eda0c747344693840a3ed2159c349056518ce1bf831a8c53144c80b461984f20de4832461798220fbc1fd8dc88c1f0f8c5f4460986763f3a301c3410d423f722ebc07302f9170636d8180856709e418282b285bf09e4182836d05bd16b61b88ffc80070e746a1800307c2355a2d2cbef03d634622cfc60d1db915661a48311200114ee17c831886f70de486242d1817a17aa160c63f0d05003e29884650f9e0b04068800e819b1434296400f801e03341ce83df07e234e2066c39d0736003c0668d2c838f0dec18d400f85820e741cd800f0ab237dc71180d107e6386a007c00f0a760b440e383db0a8609a42d142d1873a34ec160839b05a21566068855885a30f6c2a1853b0b460b4413487aa85a30f6c29d85430b460b0406882c1002e0e6c2cf8265018a032c30586111d7e169410f82d08b4b31f41ee8c748b3f0e741cd87371a0115662ac8e0107c238ca2acc3e707ba3822252c66d20c5128e8e083ed08060fe46fc439587be0fac61142c185820e541f683df07362f8223dc3f7185d0e561608395073a0e6c1fc8d2a872b0e745f142c1873a0e6c6978d3b07c62f9a063c39d0736168427e8073082d01263e7847b073a350c2c983df09463542001c39d1a8611ec1ed85430a760e5400b800f07c60f7c6a58d5117de008c33886771ac2357c69485590c32085481f80751e3235746ad80c70296337464a8049058212940014593873a0e6c69b83dd1a8515f61fd911a8af70fc41ef8c2a8af3475481c45658346069434f44a38946352a2afc4650a61156e36187250905155e1af8386885310a469944d5868e1b0436590f320ed12be31380e12179128e2938e7c891b0214868904a88f70e6c69b42d19b6a392c65082430f6d0b3616882cc887b03a407288b6881727a445680e7105910261a28e74880f113c5af440589ee12621ebceb301463d5a1e4c44b08a22e221e3c5a722ca17221e2c3470d42412a1e1c3091d750c06504863113c50a365b785db16d908562bf8f8283b312bc7c541d78ca612d2025c04b078906ee293848c836b0d340c341a1a1de07e40f98cfa83230d7419a827107060644381417981ce058c893415f836a16042d1415386e61a620a3c371033101861a78e73219e17aa029c1bb02a6) (q (ReplayFast.packedGroup 6 0x1e5c3cf85f708b606ae36b8d00809b1fc42a58545001a098c2f582670a7a03142e58055009a1dea02ac1a91cb2328c5798dc2809b003413381a9034e06ac1c7836d0f120afc02680551a1106ae00681a9034e3a0c1c88d291a1207a468c401f9946087c64c400d8fe21f1c0d5801f001a121c3f541ab894206aa243c51b0f21007e2a2853d0f421ddc3dc8798803b095c136400d803e1434006801d0a5e03340678b150eae121c54b41ab8fea179c3d185db0f6a06ac29087908f47179c6ae41ab835206ac05e908a8f3b1a9462e479b86b24792214c5490d4a10a23ccc1a9034e34246ab81ed1a311e5e0d481a71b86363c0f58c4e8f1b07a46df478b8352069c6e28d9103d631423c0c3451da616fc374477d843e31b23bdc5b90f351dde0d481a70b491dd631a877480773d5c01d84988eeb1444417912c8ee73f0c80686948e6f06f44f145998aa6166238dc4fd02f91abe1f486ae8db703ac2424675800e0f4a218c07d08620e7a011c67d00461a0a334c00b000e0512330c34523521a2a32ac5171439186623083a68b8b0da47f244978612125a2e0c4ef13ed0f2639b83c88b5b0d242d6439587da0e522bdc3f90af515f61f9857c8aaf04cc330449d861a12722a6c36d0e3514a6184861889db1714848424b86c2092a144c33d051112f688b8b3085270cfc149449786ea21aa23fcd650ca9118e1a889e488bb08d48e44357868a432a172c4f71f910ade63f91b885470c4c7db42a18cb21a6214cc373203d06e60cc8a471e9106b68718f570979058e860870480ab07b40f480551aad043e1768271053102b6186915e809b06a468c401f803e138c3c0801f015a058c0268afd064a0d3c02681a7203e0b947eb8462815b06e40b1801f0f02013418482eb0672003400e82a1021e02b431382a30f7e0d5c74140ad809a06b40d382b7064a407c026830901590a860268339002a1424236863d225a125c25c80e11d461c142e086a122aa1f120dcc163003e1e0402683090c9e19a4056c2eb067214f4006801d054211740dc83c1021e02b4231835f0b821efc276847f08fa383a276c7db0af21eb2231c7e30af21eca150c2eb0356069c23182a1100a1f1417083590f6628dc8ec834f0b5e437a150c2eb06be13b42ab87bb069e0a843828e650d961ff474287ac88c71dd43be835909da0d3c3b942e1a3523a120dcc54b0a8a14f42a685090f3a14a423189e882c7007c3c0804d062606e418d832502c506e60d4801f009a0c4c24e84e50f023f1402681b90f1a069c17282e08373193c0dc44af86ba4792056c1ad034e3cba00fc0ad0f02003400e81ad034e01347fb801f0db619d434c8799095e0bac3348fa9021e0adc1a7878d06721dcc3bd91e50f621e2a257c01d002a02b47fb801f02921e6402684af0eed1dee3cb851f10011dce3b991e50ef51dde006801d1f52043c78387768f3302b400f804d095e007400a8ff702920c4c29880d102f519d602683250cea0c4c0b14675864a0134006801d035a069c57e81b90cd20adc7d4810e895f13ec257919f0ce91cb610f87a8895f003400e81a709f612ba36dc0ad0db60132257c4ef021e12ba33acafd001a00740d681a709de19d482c46dba02a003400e81ad034e3ea47e2810f095e1a64192865f856e19d415744af8cde199c15a401f815a12bc80a801e895f02b4250c5451dba152c39640ad815a1fd2170c80523ca0b840b140ad8f0202b4175804d034e0b968dd8627056a038436d906a82c706b40d382b1095e0aba056c78102c602b2170c34f0f65058e0268313034e058c170879882c7013418984fb1cd615142a686631a4e34840268015034e0b8440184a11d323472056c04d0f0215142a681630cc60c2457e834f05ca1ecc056808713da1f8a172c04d0f02069c17040ad95fa0d3c006801b13da02b462d42e186be0ce41724163809a0b843c087a5069e0134276877d02c6200a276c35f0cbd058e3e287a3023e1ebc7ce816300ce13143ea84ed0ffd1ebe0d681a70f5d1e663cc88028f5f038407382b70c7a1ffa3d2c04d003a005417081450f4a1ebc28e87998a3e1e623d7c04d0f0227b47d3819915420c9432f87b320e21f8a32fc339035a069c3df865f0b811e9602682e10f021f043d7835920e227b43ef42e58f7e3ee42e042e183520c2417082e4857f0afc6b047898f121e92270c4e10a610c7658c831d22e91f0e13891748f7f30141c347bb86721d1c894478d86ba0d643c6452989b214a23d8d03b0e0a1b0489487e48f4f0814774479f8f3e1ec42db87a689db119427647b980e6168a3cfc5bf0b721f823c4c5b90f8511de65d8ccf051e32da026c477003a0134006810d196a1eec3c080e50eed0b860d48015003a06b40a082e102891e163b4876d0dc61c348a7831f070911de2868faf003a15347d4852f08ee2c522e4c4f9077d06e62a585450371007e00a801d003d06e634c8b370d2906860d090ef1a2607ac681404d9fc20034232853d08be0ef42a280151d5a0d2c02684fb00a61e7a026c04d03720c543e341b983720d2e0688fe0837340542a2853d0352069c5f885a308ca3f82026c7850f2213ec80a8fa71cd6152c2a2853d001a00742a681a70a6227b406684f108ca17ac2e483bd0c7e045476e8aa10f121f941a581b90b6e1ee402686028f131efc3c487c30ffa) (ReplayFast.packedGroup 6 0x1dd230bc7770c2d0f362368545079a0ed48f547cd8ff235ea3e5c5db17111f2628180828f8f0bcc0e78d948e3f04cc38f44e9866a1f4a052c13109d1024e04980a48f8b2ca43e08ba28f87073c16242e588da143c17244e9824e007a036c4e9003e01b480d47c185e21f0a3dfc3390cb50296052801e8f7b142c245402d8cfa1a0c01680248f73176c10282c30ec11ed607091b68f672da42ca8a1c8f630ec422047afa31a2c8a39fc35b0e7d1a8e1a991208a8f25c431889b28503151c14045338d4614ca3d6c51b13551ea611582310661151e2a085470bd6424a3d2c5b70b7229ba330c35f06ba26fa1cbc35d0cc100161cb80048dfb0e5c37e4533872e14ca39dc3970e751a8e1cb86a2841f083c29e479385ea2c8a2a4c35d06b6257a214c4290a911e2e0aa8cdc8efb3de4768875685131b2c1448ee28de70cec1ad83830e0a16e410282890de51cfe1ac8a9a8daf1c0434fc4cf0a4919861ac89828c931e2c344463984f20162245c4fb0a5903667d68f930a1a045c0a9852f019a10c424580d90a0d179e38a8dd50a9916367428e710dad00ee0e18f7f0075144e19d8e62848b1bc43738359039e091224ac5e31e3d11661d884128733163422c4397892a0e5c3fb41c18382431a1cbc3990f26146c1cb44958a320e5a244c63d227d0c8e1028322856718f415944599d320f6402d8432879b194c324802082c714f40ca400f82c6003a1d6cbf104d23d5a1c5c3ad08b10a862f382a10d2a0df42c485ea837316e4330418b86761a7c874418986fe06e207ec313056903c61c580fd064e0c9404c808d01e1041e31480a10a26029c076877c81f70bb439f40f581f63d847ff85e3026201ac0bb401b803640b407c80ed0e5101f663f846d0a2203d4896818b092a062431c8325076612240cc807d03d103d623680f5020e1ae481981e9003e0f347df46b988da14440cb8a150d7207a218dc3531f79006e096831b205a006c19583250172062c8d285e28f3f462c769413788ea04dc0798f3c8f2f177c22b478f824a04bc2f140f181e21ca425081948f071ca40cb477d942a1ca605c87288ef340bc1148729816a007a38ec4a11e4108a605c82288c8310b47a444a7834e3ca2216c0b90f3d05ae2d6816a8733418c1cc8f2107b2350a1cbc3970fd90b260e782c8872f1e943fb842d02a60dcc25383970cde3faa1cbc3970f05129e3be83978e3a147c2168b0d094e1e3c83a8397097e032429844a78f2e130c3c983978f4a1fdc21687970732051c08c839702a6190425387290e46120c07380eb0ef240443de47a58a3a1c723cbcfa90fcd122e2868f3f1f26045c218848a8e3b1fa4271871c885b10b43e4471d872e2c343cb84230e3a354469b8fa11d920eec6ab803308062fba3cbc7970a591e8e20e80208f433d247c291ae8f3f02d40d386288eff06a400f83b7092910b63bf842c8f2f142c3ec477f89f61e7c298442d8f421de44f6842d161a1f2c3bf8fa90f2e1f723d0c7890f3f10b422f87d88f3b0f441e983bd8a6a001c1de47998c623bba25ecf13096e194c15c442d8f3210b47e287f2873f0dfc79084bd213a0e7a3ccc4ef09c6108c58683970732350c33a8d368e3b2c343e6442d961a0e5c2db833b210e1da438e8799085919d633a83ba8f3311343e6479789a20e5c2adc0e70ab644a23c8c27921e9123613c8307200510fe1d6843f0c4e322c42c85af091a3b6a3c5c6270d1616bc64547898a1a14ba3bec0cd0f051dee2db8a368d3b01cc0bb42d78b6e412a12ac2d704aa1a723bbc7771c260f8c715477787f60fbc6ff443f8a1e42f479c80e10ed6442421f44598b42116420d4775899e44123a4cd1b1a460f8468e473f8676423c874472d8bc63d34041442988521e72388c53d03311b5e19b83848d8f146428d89b88cb742e40c146598a1a1b42109c2130105192e177858184e23f8a208c4110b02203407588708b03039407488f68823236442a80e715cd00b62c0802d0821003600687748543003415041b9801a06e231ac00d149517c6006865a80db003403645e7801a196201ac00d0069178e0068748812300340484003801a000a231c00d08c50ebe00683ae8b970034363454f801a271a2a5c00d11c9151600686348a7b003445f44a1801a22b224bc00d092d121e00685e28873003421c42bf801a2182156c00d0c9507a600682ac8353003441941a7801a20ba05fc00d10590156006873e804300342a7401f801a008200dc187064a066200ac64f212500363d0800d04d21ea40068487002a007c3cb801f001a09942a58545018a3d242f88054802b007c0068265002a006c05f84a1192206a429e80cb094200340d382bf0c1607a438841a98942007c0d48d148a7b12840068265002a006c05f801f0352345400f800d0a7a182c2e581eb179207a462645cb8352069c6b38c9703d2363229ec1a9034e0e3a250c00d090f18443cc42bf803e0afa1c7d02303db07b46dd81eb188d07b60fc81ed180d0afe0d481a72361007e006801f057e182c3cc42bf801a09a40d38d910f16032c3968c86803f1ddc06282bf019616bc0068269034e0e3c62a801f0f510e3e0068269035207a43be87a8857f06a40d38d69193207a6006826515e501361a8861e801b152c2a2853d0352069c006826304ce17ac3f8804d0f4206843c585cb0b46))) (q (ReplayFast.packedGroup 6 0x22242c588870e7e148440d90310a3a219a39fca830a42207c818851d10f5162e43c858b10da218c44983590ef5162e443858b0b6e1cfc4e7880a8e7f219416b876d0e1a3b547d3884a8b17162c39f8827103620a4541c5b7139f0d7c51b473f8a4222222c5c87f0a42207a02ac37f00aa3c8488b8f49213a19a44e7807f1db90de679082291e9204d42f18105820a1ca2030c65121260dec2c5827906f20182264c4c900fa145c5c246ad8bb63fa2323c4c900fa145c28c8b948a7b010c35845299e1e0dec8598528894f0d247d942bf868e16fc10287e8855b0dcc3288fb30616191a14ec2290eba02d415f84a7034e0c9c04c85e30a7a1ab2107c631230106fe1a78377061209e47e9914b0562433c0df829d055a083a264c07d15ce132457e873f166e145c541473f95162cc487d85e10a2e1cfc7584a8b8e0a1b2c28b8a8a95073e9c541405586a6027c02a4afd899201f428b826904c22a0e56088e5174d1f0e1828f52899301f43228afd0a2e01f42648b4715ce05ac59b44c98f8601f459b8a8315ce0dfc03e8f21222e2c64264826b0b9a43ec0a986231aa2356c33481c301aa199c78587d09507145c54188ec966f01f4598c5170f592c6653b8579121901567908f490cd201540c3471586c21c5258ac22b065d2bf62ac8ae68f8701f413386458a2e2d1a107c20f0c89179619a81b10bca0c8414a471585ee1f0a2a6c7150a9a01740a04af380fa29ba573c51700fa14645d44a8b9da629da541c57914a929be28b8ba894c71c0c89d4a4b88a21492523ce91081123662dd8a4683730bd40dc407d91b23e9c03e4a47866e468c18f87e893ef1ccc4f4c6cb137d27962df895093c7113c29240bb801e25b205bc0b70176007a4e3c7751689236603e851b20421fe2402c36120091fa681c808722651f2e1028f9a87970da48cc407d8f960f2c402807c8f970f2c55a83cb0fd21f2c34790e4900b0a645c543cb900a086c3f485cd10b1075e1e581d6900b1fa4402844f00fa099c53d48058a3601f414c87f920ea03246a548018a361fe628c89b08fd73b4c4a847e984d601f23f3c40b19691f062358d4a896f12dc25a40938ff2024a122c2f304891256005849484ab0df412a431d85f60c72154c33f0fd50a76154829c8e230ddc38846ab898a1aaa3cfc35d0fd1092e1bf824a83230bb40c84785866e1e12205c14b08151dde1ad835f06ba25922a2c35b06ba258a225c359150501f603e87d5100a01f63e08545089601f455583c9130609a452f407d8eee01f43ea47778f8201f42a2851b089e256c4d789830f3d01f603e880489ab0d6c1af8abc80fb15143e084e709aa04dc818807d0fce1a843bb47e79002212a26ac44f13c6271c26a88cd130609a446144d58d421f9c26a87051cbe44c446c87911651271e48889c71589278e425880f138f0d6c19d84d521a923664898a1b15f51f062a287c1167e112c59c47c190c2219446c81372062139c03e87c091b315144e38b3f11d615e446c49c79696113c59f49bf8b6e460a2a2c5190a891e7e13489488a8b15143cf851b136123661348a528d3f146c41045458a361e7c4cf879f12b623643cf88f710423b6422b87970bba151434f87390e1a420439c870d1cbe24aa4c1c35b14c523de4d788e586b61dea34fc69f135123663cf88618a36262a42cc5bf1ab51e7e3cf88058d4214645c5479f900a216435088ad0f3e40c409b88010eef14643bb48598d42218442c886b152a22fe28c8a7c90c31a8443088ad8a322b1a430c83310c221ae28c891290c30d6c50d851915f61e4459482f5078a16dc1348bae90b328ec2bc88cc90af4794488485586b644ea419c519111120be36280e7174520b68948ba0901b0bd4838479f8f3e352a402c6a1100714645a648019002144405c80b5057e129c192809903d20662400c1372062200442e82ed10ad200635c885d10ae220441e863104e20d4c04f8fed1d0d1ffe19b8ee48f3f11b428890330172030c25346b986761e7a288c5110d72026450a47c1968a2c1c3e08ade8f93077c5f84137826e1f2404c808d0e5207a40cb47c9826e04143c181e90e521f22082c351020a061a3fec5b715151fee2ed8b4a8f93066c19687c914291b5e36b870a8fef09f431d80208feb02b488747c580660f02052c1270262029421d87c4896f079c25b47f38fe612e20ebc50103ad09066808241182607ac6cb424183ea09023c6d1250f1a07c4885478d8f1a362a3f9cf7309691fc66a28d1f03e2343a0aecf1117962f7c0ae8be68c3715042d142c18c360b02049c01f0126020a0e4d11103923c323f5c27101ca45f2329c40307ee307a2a2c5450fd50f3e280865303ae19e41e583cf0da911fe1dc856b08fd1fb623684b500be3c6a3f5c4dd0c9e19e42d087e08fd30d7c1ac89888fcf0d7c1ad8ac68fcb14645d147e386b20d6c54c44db81c2136a3f0c4dd08da193c8b187df8d2a39e425a47dd897212d4098875e8f9b137478d83cd89ba194c1e640a9876e02a422044bd825a12f22face3d0bea3902307c7cd07c2183a3e6cd3d07f62f8a210c033007a05da04bc7cd012e007a040c5a9010210823edc5370fb31a6482a869a8fab146c4cf479186121e423e9c50109711f363e6801e827f40ac2be813f1be90d961af836906c91f163fc80828eef1f1457d477581d2) (q (ReplayFast.packedGroup 6 0x3d248318edd021b01fc8c9401d808e012c004801c809703147a44009808e456c0ef90630b3e0994135826915ce3c8402582dd03da074c16d82dd06fe0eb45f881c5038631a429b800904320cc41aa8f2907b210540868ae3073a12c456d8e6b09fd07b60e489d1140227741a2820506b61a8487d8adb12e60e646378ddd1bae37a460b86dd005215cc35741df8c0e3b72025c0471e42418c16d82dd0b3e0994135826906fe0b6433783170d423b74336864d02523a642e985dd0c0e3d2420c909706620ccc025810d15c61d4c0d081d393a216fc50b410d94ca16fc5b0404b943e0e3c5bd875307e229945588aeb06462c5a023c04704ce287c0258f5516a5012e0238267021a3e54025826b0b9a29c413191ef0b0a078485882ac83932cec0e481f103f6301a0e4cdbb03de311a02ec05d039207d40fb8c468393305c0fc8de8821b012c023826b04ce29c42e68263143e450402e81c50a6a14dc2f586970ca2072202ecd6f1b1207ec5fb404b808e09ac1338a710b9a45040258f951a09012e023826704c609ac8a08a1f072229c42e6853306e6012c02e838f038a070c29a8537001217ac10c82cf0d2d01763aa82cd0d2e16ac3a5404ba1fe07b481181c5038614e429b800900160e6a023c047015a2dcc02582610b9a29c4692814b1fee0c5a025c1df0096067c02380ad16e6052c065826d001e027c11b809b045a169475f8585002601740f0810d059a10f2025c047015a2dcc0a581df0196021402582610b9a29c478481d30342349412a831683a729c44e88a0113d6285c518878522d9012e056814b019609b411b822d0466003c0d08f0d059a0c5a007cb81001d011e02381df04d23c2413280cb019e012c308860b0b42166c78784570f9e2b6c0f083d1143e2eec12083d114f2194c0e9860c8097011c0ef82691e12032c854404783be09a478482650be6032c06780c10b9e0c5c787860b0c0e0ef45c38ec5008e194c6488d53009634fa329c5bf14f1173e0ef80cf019609a41328f09061a173a1f8c3f10ca620521f8c3f107fa0ffc61145cf8b9e2cf43058fc30779173e30386110b9e115c0f08b189777305c6ee83e91bad2cee6f48c1703e636720efc1df015a2dcc59d4155995e32940aa8bca972f16dc5804b3b970e2cec57b4b95987635b41f58c2a9723478461c4b81942e16dc5184b7b9882391c0f98db48e7b1cf44a74b7395ee0bec5a44b5b9e5a3c9c31f41df83be09a47ca8b528c1b2fcc1f48d6a83bf09941348b5b08ce18340688f0f08ae077a3c0caa7040a1e025adc26504d22d6c0e18f5516c70024003905c96b709a45a9d1411a112d0e004904c877b068450f41df8f9e077c58c8753038a185c29a83d083bf3b140f081df077a185a59ec6150cda1a5259dcb4906321c14365916d17552c660d0917b12711cd639a8d008f9f29945758b1715621f3c59d400f940227ac4ee835b001d1b3e06a86ce95fb402484c80d295cf03047a448199aca206256ecaf715170d7c50d890e95070d6c3dd49f580ba05ea2a7d02d1ec21ca206fc4a10a0206640cb832b01721ca42a780de939f1d4c8cd45339eaa3422058c0b3016214ca4ddc7050ffd25ce4f5827113e904ce186813291270d0c803486d90da2eb243ecad3166a073c519449389ba11b4249416386ee058a43dcd07042a340a436c5db158515b600980070ad9219e039845b01a5218e1c28ee506be2b4a42cc44108860edc20f801e909344fc3ee47838a3e2e920bcc4c502f1064651f8a4f0236064231cc30706ee18e225ec4bd20591cf60d8893883a706c457840ad970e2d2439e8431109202b40e989c1038e14745dd41d384c20d7c2e68a71067626fc3b4876d0dc61c347e681d3009242ba0e9c2eb129e24e442986f512e620ac4538087190a089406581d2815b2eac424873d06be10c419d85b71f9a02b473590ae815b214c28e80ad1375024e39487830252024a39fc73f137d2126290873c8f1f0c343c7817a826704cc275817a8e8f0ce43a3473d969210c439e85b717551cf639e8bac908f13dc2eb473d908e095c42489ac882f1cf420b484790920cec423909f215e3f32429c93905e62612424c35d146d211e73589ac908b0bcc7e6483980d6007a415c2791f0120a603984fd239d209e189871b80e61c6a40dc0ef01fe007a3a7c3470c6245643a79136834b295c04388ee8347068c0d286fa90130d041a38808900f3b9438186e70de2092a1cfcff7073d10c6403826b08610e861a383a0900f10c41348431100e206c43c481f85161bea40dc865107a16fc4e79019111106361a8907b01e6178c0c6480790f210c444284690f12206c41c8579100d206e41e898310c91d1e8ac82f90e8d1f3e1ad82ed04e21f3c3ff48198b2e08f22bdc57b1c6d20567018e3307f230ea2c5c58b10951ab68e184a315b915ee2bd8e048b17176c44444ab86d21ab2218c58b04ce1734218887d20fa20ea218c58b04ce173484d8859108903660a981170a1a3e4c06c80cd0a5e10c4255480b89c614c22c5c8790b163fdc43288870676421c3b6870d1daa1cfc405884922aa0bcc415480b9f4e20648aa82f310291cfe3b6870d14050e7e76e86a10a1a0e7a2c5c58b0e7e2244436887f11260cec843876d0e1a3b54429880b06ba3e9c414480ba3ca1c9c423473f90ca221c54188788b17) (ReplayFast.packedGroup 6 0x826444835b105d081e31e84dd0f9a11b424483cd0cf204ec36a84b483ff13cc32441f189d607da07ec1f101fa037e7378fff0132023406f40fd81fa22fc28c8913152a2e2a07ec0fd117d07de2a780ff03ed03f60f8835b10aa1c14360851912261b148e280e1010a44ac51b86270b5e03f48f28baf08c2450a0fbc54f025a01bc0bb41f183e20d4430f84c9107a132428c898310fd07c643581f1099220f454a887883e320cc28c851706b61b1407380e1175207445d141d5866e230a0e9d1e51491074631e8f768397137c765864f090e2122086c37f1dba418c7a4810d1e4105262339148824305f40e5868281c7119c6be40b38a1e1dfa054c34d232d011e1ae8746801311848ce400595ee287c023800504ce002474782631586243c53c8095867e081474281b10b721ba2044ceb70a6a3a22023c00504d62eaa002c0051691009e1a08631012a130c77e400595ee002400280270156011c17c82fb15b639ac41a4047800a009c13083190e0a1b04054804706b60222054cf91121d011e18c87050d961b040048047000a009c13080a9121e0f1414985af1a123d6c7b1848f22ce3572054c3190e0a1b2c7ee87030012098479081ed0232221473581231e921ca405780b3078a16bc0548a271592091459640b391a222ec12288e8811302cc84f4027800a011c01382f905f6022405e90e715b5022617d80090112041c427888f0242210a044c089147e43ac463408981120bec071812186b63b54142870481c74614059ce6b109d02265438ad101662152013c005008e002418c87050d963f740718027020e34a418b829d173d009e18c87050d961b04381812114f20c6438286cb1fba1c2435486d90dd61b7c19a84230b720b8434388bb0f0e245c313862b0c5e06c42f28765044603840138209040e420c04488fb0d6a165439d857503fd048619a8a87123e412c79c907720d645e410e828b111e1bec024844a81c72eac56186f314f102ce38286cb0d821c0c19a8a8715a2247c1ad82051e72207c83540798b5e430a002c12104c242d40908047001202ac19a83890e0a1b2c36087030dce086c21185651756243c8258f3920ee41ac2d885b50c56009c071828b0df601e404586b5000a1cec10581d50bb2092405989ac8243011c0908335063e0d744a7893913821cf429d85b9208d04860048047066a0e2438286cb1fba2eac0a48b7305f207440908a2682930cd41c487050d963f7437586df03a6253c49c873d136a0b842dc814883a712bc53c4149844a1794453808501c23ca2023caf7008e2d2204ac6310d19011e1348a790292011c04a8a1e827b10b4288409586760994004846105f206c443187050dbe04f410282230b5e2eb41e58b251cd602545458884827b099419d82f910c61c143658fdd0dd606c40048ad31592143c09e8a9d1cd60a744278a3511a104f6138851d027a0a5a04ac377053a0e9c3148095007a0664001819a82932d240a48a1e83a322ec148838883231b741438138829309a453c82f9008e468413282690676218c38486d90e0a1b7c38186e7001211842f9842303620524102912f051202142d785b30b7a284c0c8856522fe09cc22a86ff0df906460e882470ae207fa0a4c265158504f614a846f1599011e57b8047143d04868338834808f00240908047169104e67808222824311841348f210096418c0ef915b05ba273c0d040ad88823af41da87a2808f3fdc02382f904d217fc004846104d2273c1328d71062e2cf430585df1f860684039812102e61cd43e7404785f209a419d82650012171c30385c30be2427c1c287050d9616bc301904b008e02b44a78a81118e06448338842808f09940238960815b0d040d8820504461b7c4dd404784ca181c22b851f1599002650f81390012099c53c4009808e00240568b73027a2bc45708b0306762e5c824413d808e02b45b98139001204f41308a711512295c1a09048827b011c1368009027a02b45b981491bde05240568b73078e459c6f84149815a2dcc0a5831702920d04345876d0e1a218c5ae851d22e105261a0868b0eda1c344318b5d0a42263a09ec0ad16e6440c19a88630e0a1b2c7ee813d17322e3c8a88adc827b16dc7ee8bb522f2454448f4139808e002410d85cd14e204f4131813902922bc45488b0116060d142558ed28293086c53885cd0362363a09cc1c51df2459c09c413d843629c42e680ad02962dcc6f78317027a363c0d88ae116062914824413d98d23e547aa8cd11caa313c0a681f319f20b546e141399f2a3d547c78e53189a07cc6e0404784d2287c53c8af704d209ac1328009170e0cf402382f90f6e218a023ca570362295c3c08b40803b0fc45c8400f8016001c0a4400983a6011c02580091e42003c13382570b9a29c47a48a1f003a3e5412991ee803b072402e90b10a6a0712007c0470096002409c8f21003a09841bf86bb216202b40079063008e012c0e98f2106fe0b6c3d483d48273011c0258009015a0074130800f03a63c840f88139027a079c3a09092827b011c790804b0012074c056801d04c2003c0f88139027a2dcc0f6837f17e23d6c3d482db21263d2c1ce841516d507c6130804b1e420dfc3978bf10f52036c16d828083a7011c025800903a6099c056814b21f60c5a0e9c04703a600720f6c0c91e91074e790837f0722))))) (q (q (q (ReplayFast.packedGroup 6 0x10f47908f49016a1284037837f222e06d40d4812301220edc02081a90b960a9c202443d836a10ee13f82de8517081453186fb0d8a0a2c895427fa05a02e405a81a9025a137c34e827e80b30124186805888673e9c560438b89ee01cc1c5427f88da12f20dac27f086639ac21d8fa7002a3c840918f490e5203e41bf91170bc606d424a8333087a2d1459082ed100d10f67d38abf087710cc13f816b0876005473586330a2e2b043d78b468877095c219c27f00360b7a216cfa70a3a2b1a1ecc35915b10f361ad835f11a90f1e28e88f084ff09fc1e386330a2e2e721e3c27f04ae00548b5827f1e9202bc12b80151cd60f1c466405986ee016213fc27f0fc90f2e037845884ff09fc00a916b10d509fe0e382de82570d0457a4059825605ec02c806f04fe1de21e4c0eb22090f1e4618fdd0ec21b9c473836104be22d21dec4c1220901c607f807102f90ec6189882886830a0c1a08290875f0cac8e8914b1ebd082642a904504110e7628b894c87371fac4d343958ffa29ca1bdc30710550de64db84c113790a4e46c829286ab0f243e043418682146c7d38948868309947d3851b04c6262c123851713560b944d7879b12fd0c868a2837a85cb195c38f42db9d260b940f2416f82de3c82155c2ab1d490b3e0a18cdc848f0a0c148826105b60b3c59b804d048d0c6e10f81fc848f091c28d82cf135d091e1238321059e208441e84af10c9091e1678b310a360b3c18d824711422524204876b13520e3438b432386be4792190c28304c60a4218dc2cf0ff10b962c784ba80ff01fc4eb42e3a3861ab4251839508f50b7e28c8a6e85b70a0c132829085ab0fa471142cf85063e9c14842ad819615a20f4d1bd215506061a1818080bf017c0f4410b88da042a14ec5390a6a198a14bc3430fd10a564db840912950a4e28c89c48523145c03ec01500fa1eb2144c6e3112501f628d807c850f1a9c20442818b36182c3088f6b00410926037883881eb03d44d8407d80fa005414c87f881eb176c4d7407d8312005407a807d168e092428d898304d22532124c249170a01f612480f5002a146c140807c850b3a5425b425f840a3fd2124c51b002a26ac00a818901ea097c13481d101c244e44c582490e0a1b0473088a084bf03d400a818904be0a0627582550ff1097e4c5804d06b6097a12ac27d0c9e1e5c22b85dd0fee00842ce8678849321544a442418ef6240a07ac0f5002a1eb207ac01501ea146c4d740f58312005412480f50a360d6c12040f58a36095417284eb06260d6c07a89a911421b1428c912b136211f429489330fea36644bf42738812225a12ac7f906b6091c12a825f9352228436280e71041095612a834f06b6111c070825f089220844d48ed5146e133c38285af0e4643dc1d3425f904226a436b8ed484ab0d6c8f289488493005443042478c9e458c244846d09ba07443f684b51d461b541e142418ef6267a116c4511325038e2d080e2841717743fb40f589d603d2100c81b02f9062600a851b12b5015617182de802b00542d68055151902b67ba90ac81033c84091837f222e3d240b58ed7062a045c2e580810a2a444a02ac05503123fdc39780ac80ab062402a40158312005456f41e987323d2c8494189831200542ac86a10c89077e1b8830e8313005428c85ad169903f63148189007a077c30c40f786aa0432056cad91a32073c4f3409386363e5c35180ed0a06024a00ac015015a037628b8af4815b1a8400a80558a322bea00ac01500aa145c560406188e203dc06e857680ab1a84456801581fa0dfc05680151e923c8488b80b510361284037831302fa015485f866720c501561c0826c802b02b400a84c906b601543bd887880ab01f428b888c802b01540568061002a02ac09dc5171219005603080ab101e0054327822d00c202ac1ad81e91daa28dc38585af0e0204ec48588f5099e292a0f4c0ab1221018603081e904160d6c1038ed50d8a44ac38480e101ce189c36c8517173a420c50e8b230f662da417f81cf00ce0802103c517174d07a61ad864f002a08b40f488871daa28dc38585af0e0204ec4378881099a292a0f4c0150c9e08b41ad81e91daa1b1451b870b01ce16bc380813b16ce134c52541e9802a174c327822d00c20d6c3628ed501ce1c0c59786e70de228a40e78249048e02bc190843302321c5202ac0ad03d201f402a84c9040e203a02ac37900a9081e1ad8339040e0e2438286cb137e479441d41e9809a07a4120835b0a2e094e46291e5123509060f4835b026e215c46141e986b607a428b8a7723ca2e9a11bc45b087d085e41f91e5111507a61ad864f002a08b40eb81e9107a479444341e986b6039c36241d79742479453a413b802a193c22d84e70cba08dc219813b012211041d881e9083e35ec10b844303ae17aa11bc45b01721ca404887b0845b3ad424484dd0fda1d7c21d40ad84d20dfc0568f491e42445c05a881b0942070621c8313038102b60568219899201f4105c517110502b61ad852308c243ec21c86a10e5e14e429a85370b3a18ec2e3805520c60e64573804b075e110405684ff1eae1a0c0ab81a105d6282445987bb1061082619b912e840f05fc1ad84c904be1efa07ec0fd040e09a40f885ed1aba145c3d5420781fa14641038af30156244a103c51915e6146407e82690bda13b4104820714dd) (q (ReplayFast.packedGroup 6 0x91459741aba0ae2b120d4c1ab0ca9049e04f800900da09840938aa10d8a03ac21d87e4816702cc4c580b3100618cc32240fb8ff62d32059c00904c209a40d4800904c201b4059807309fa081c07d8f491e4218cc0f680b5017203dc02f84131afa165c01e85d70ce63c2a07dc0590012027c1308aa10d8a038407d82de840f0024134827f045e145c103877b170908be27e8059001209843f140b3801209a4291835480fb145c598807d016610144b641a98faa23dc4ad418980822d148b5809e824f40c416f410f86ca2aa41b08b0e82031fec55140fb825a05da07bc4a10ab9027e0048269013d02fe32784eb0fba115a04fc00904ce0024093809310c2146c09380091d4241a404980bf013e25d428b89b7137a18c407d810e813f002404f8353030e03840558ea104c241a404980bf031203dc47280091d4204020c4c18911ca25aa093c51b10d62284319813a821f04cc593410192ba3f7431883bd0ece257c3768133021e255207bc95913420ef48c689a3026625f206bc9bf0eda1c3427488e6816713dc2369163024e04c4059404189ee04041db80f7008206a406b822e846f167414041c181fe07020e1c50f10b100667bc88188023004400c41b586c2097a0b3c4bf07e10526834837a8093012431c40a98a361e0a04ac283052101f6141807c8103052c323407b8296132200cc0190e5901b613080148013146c04089490a3602a4004806d01020d0403d84f500e6059c14f83150292211c6948d090362038414790bd112901ee04a800900da02041a0831509ee0a646a8807b04e634241ce81b1098e24da04ac095010226ba0b3c1c31e1231a40da4095801201b414f8081068202520a4c899046e0a9a04ac14904c6146404a41498a3225da04ac8ab12ca025449e40a984d60022036c51b00da121a03dcc691eaa05f2036c00904d60204004807b02ce1b1c03d8009062a096438d80e1029201cc131816701020d04260806d051602a41b5847b067a2e9c0998b2704e23f742c0876105de1bec10289de81530d04040800900f6059c131814904b201cc260806d05163a3c4ba837912c60e6c19e8133040a0da4054428b938a2efc5828ad502660cf47ee820506ce02a677b8b2680db052425f807b00123a3c12c84c102ce098c14582930a420cf400483150e3603e407680731d1e17341318167068216e4204876105da01b4099808d1d1a140414280a923de27e44f083630f950bb6004816717510a4e004807b02ce0a4a145c08106820a2c0c4896b12ee0d142278fda84b30204004807b02ce052436384cd0a3614644ce407b8a3601ea0c0c1810d921db4204407b810200241c5829905da01ec28c8258873b461c497438b8a360bb40a4800901020de41c58263073a130449a809512b90e7649b809512bd0e2e45284c111450bb61a08081052b146c4b6407b8266127403d80731d4d096645589b9131224f4075864a829305242758d5082930524004808102ce475a0a4c00904d6146c040834102920cf412c87670e4a145c45289b30a8e1b6a0a4c51712e1029e03985a10291028628b851b13190026050851b090e0024535800901020d044b680a71da508b63cc8ed283970be4176892a8013002404087d4831714744d840a78eda1c3423740098012028604088608013146c0e5861f064a0c9c8338081068200244a0894b0c6203ec4a18eed0739002604081cb20ce187c19483330c5203b407080a701420d041168461052a002405780b70716112c0c58631230e24d20c5d12b03160d6c1d9444b831224a480781cf087b3fdc4b3422d8102072c833861f065218a407680e1014e02841168341135225b43188455225508b604080b710ce0a542248993068208b4266910512d908b611689b687171ddc1c5876d0e1a3cec1c243b383120be4493438b92da3f744d442959af620e4069428781ea256a116c22d126909661a084090d120a543188974845b165414341cb8a3602044c5851b045a020445081cb0102256c54a8948839709640e5843d07160eca21fc51f16d10e2e1c580810fc22cc21d9c51b052702043fc428b8a422bea116c2650397146c040898b0a3602041a081cb045a25d44a888a90a8a258c19a828a845b02044a4808108aa47920e5c22d087a020414989511152116c25f850f046e266c26389bd08da0e840e5843e8527119c21e8081090e47941498b3108da072a149c35f010226c2139c969098e25c2116c22d087a146c040834108b209cc1d98951134e0a4c81c86c10e0a13a428b89870aae26f21d9c0810766251c22789f70a490ece13988d904b302044cf422d8a3602044d7844b087a020412c8335045a1ce4523870d0b2624fa116c0810766149411684551662136c362444b8a36020428b844b0ff1121e040894888fb3eac85d8892887b146c21e447b86822be2237c53b1265119e04083b308b726bc4cf88d9129111664ba894112d6236444c4273810222a444f827313c511561ad895a889740844d5443f8e0a44ec1af89b0887b020412c8081076610168b589a88767020445042a7928225ac2bc889884e7020439986cb04e509661a0896c836b0ecc24c8f7f008106a686d8e9a8167143c283841f0165035e12c80d71d3503de08083b70809020621e8f211e9202d4250806f036a09fc07883410a4606a404080f68353) (ReplayFast.packedGroup 6 0xe2c16b839c89a7002483c44cf889e0bcc145440f881e00cc1df4009801242d2266c00922cd1326004886c898f002443e44c18012214a218c0090861069600481a48977002431244b780124682258c00914e112ae00491608947002442f449d80122ff224ac0092149124e004909e809f0024027448980122092243c009147d11ee004896088df0024427446780122e1a22dc00909ad11660048bb088ab002454e4451801223a2227c009163d112e0048b0a888f002459a443b80122e3a20fc009136910760048b2c882700245a8440980122b22202c009176d0fc60048a8487b300245d243cb80122e4a1dec00916ad0ede0048bbc876700244cc43a78012229a1cec00913490e6e0048984873300244c7438b801227021bec00910d10dee0048b4086f30024448436b801220421b2c009149d0d56004894e86a7002452b434180122a0219ac00910690be60048a2a85df00244ee42ed8012274216fc00912710b060048a00854f0024477429f8012248214ac00912090a4e0048a3285230024513428f801222ea145c009142d0a060048ab884e70024468425f80122b3212cc009154d091e0048884848b00245ae42398012270a117c0091731088e0048ad284330024544421780122df2103c00916fd075e0048b6083a722ac28f891c839732fc66483e1198506ae5f7878b1aa1061686b8184834f0fb4612419d8c860bdc670419586fa1a620b5c50d20f5059e075800c828b00245d5400580120012095c009121d03ae0048027000901660048a1e804f13ec02c848b1fee142c28485310256009c0f680eb15de1f5c58e40eb971a147c4d04027828a04ac27d80590a62122c2848ff703da0ce427d853108ca059c0b589ab12da264c2db80eb004d05ae4b78981039616dc1ac8fcc82cf059c3a78d5115ea130c57241678a3e2e720a2c12b00b2122c2848ff7202a2c9c5d087d715f104ae245850b120213ec02c848b0a1214c42328449025607b4450412ba02a24441ae812b11b623d445a85b70c621654342412b91ba22dc19a85b705f23f3206bcab51f4e267a02cc0d7175204ac0a2852102ce13ec57a89ab15822e7402c87ae828b13ec28485211fae05140b3cfa71355051680a87ab09f614ac2248513170904f628989a2825740545d340d781ae04ac28e8afb027a0ce47d384fb00b22a847eb8b8b0b6e3f3417c8a22827b147c4d8413b94421d1c5d0412ba02a14745d740d789f6405409580591fae04ec48d88df01ae240a09dc4fb1fae016409d851d11c2035c484413ba02a1474491412b91421ef446d890106ba04ac4df876d0e1a1bd445a412ba02a2442089c6310329007600e8167022620541fa8e08822710048e540f780122daa06ec0090a3a28ca051c8130b7216dc53640a180122e7a04fc00914f102560048b24810300244d6407b8b7216dc528404180122b0a00ac009175900365a48009801a00247d38800801b14640208519012a028c03d8015013e1dd4004808102960a0c5d1850f0a2e003407290bd0c4e02842498146812b028c03d8015013e002404a835b143621aa051c0a30012027c040807b0a2e04f45d440a380f6005404f877500122e8a03dc5190a3601ea050c0091751027e04f8009111102560048b4c80f700244d8404180122b1a006c91300130024006807b0356010203dc00d0529010603d800980120104123407b801a2be404a800d014201ec1ec81d280f701ec00680a1052a02f40ce851702550286130807a812b00340048ade80f7003404a80150529003603d800d22f2145c05080090d422d1a006c00d01461a8409d40a38a360034450407b80f6145c05186a11105028e004804080f7027c34f400d8146037407e800d00f61dd405180dd01fa044a03dc0a30a2e027c07b807b013e028c06e80fd04ca146c41188170c6246b206ec0a300f603743ba81450c823e9c0558abf06b6075a0a2c0a3028a00360068b30828b03743ba81138a3626a206ec0a3013e01ec06e86411f4e02ac10c835b106e085a06ec0a3013e145c06e80f7801a220a06ec09f00f620841ae8837110101ee051807b01ba0036327846d1d6a137425a841d083e1fb400681a70b1239fc22340dd8012271c07b407b8146027c141807b06fe19047d38f21222e02ac07e862901aa05140898f0f011207b41d340a18012218203dc0a10013098c04a800905320372004c00900f63a3c28b816b053224320b5c29900123e44364876d0a2e09ac5d38e850532099c53b400984ce081c0b5821900120d044048207002a088c28b822f05322102117c517081208143b08f1d110640c442e4223801209ac28b82991119081e14c82068433002442542078012081c28f8882840f002441041ab8bc200520cac4bf0471016e1e98f8b00b606520d4c1af1eea457411141898732418a093c1251e6103de04f88648167021c48940a38432027e0048267008101f6160861b0c7d01b603990d88083146c00482610166010404f807d0ff1010600480b3014601b414180411cd603dc7a48f2106fe012c05a8189094103de004826904c217b455180fb1ab90106059800900da0a0c0518261024e3d24790863306fe39ac39781ed009602bc05a80b901ee046402081a909fa0f2a0d4c09f067e0024130826908ba06a40d5835b0d8a0e240758703040e11445b342079452))) (q (ReplayFast.packedGroup 6 0x25e1a580cb01a201cc1348097028a03bc2298f4103ae02646a540ef80e609a40a280f7012e034404c8d450b2a016204bc005069e0314068807300de01ac04b80ef04f60c4c15782a308b903c6196820d04221f6205ec3d11f62162434a4093809a10c2048caf901d22462013c5f30122009c7d385ec804f024c0ef8091004e03c405e84c91ab903c604880270126037c024902d1aba03c413084c881e304ac078851d07b103c62238293043209141ac82f30b19024e01380048123009c00280911e4205b41bf817102de095c2f9855909ee3b7479681b71e9202d438e825715ce09b45fa834f037a2c5411e82cb237d0246013809101e20dfc04940f19e42048c7a480b5049202b40be80d786260012056cf49016a1c7431980ff01f2059a048c5f30112009c04881c7025a40b425e84c90bda02e405a84751c9e092400f8c5108420fe470b4091804e02441b88093861e0012048c5f30112009c04881670126041c25885cd08d60264720409181120c4c06b80f101a205f4736817b01aa03fc0948f8b09421ca404880531af639dc05640f1804e17cc04480f11f4e360c26485ed1c86393c1f28e2e81af17cc0138313011211ac04c80d71c7103c60ab8f8b02f5035e04480270be6026423580d71c7a0fdc56b91bf1c0d035e04480270be60264235876308a6390c72084c904c212c204cc44d08cd009e27d85f30112026400d810d1f4e17b47eb863501e209fc1e9820105a614c406780d11f1a009c18991bf05c63afc06b82d706620e442ed87ab09862e8a1c8cdfd07da309a199c5db16510cc66d08e0d0486327216bc2d706620f8c6218c0304862f1a198cc2d1ba607bc6d442d787f20f7c6198bff04862f12100c635016a03240628ecf0402009a13fd02d097a0324116c5010a5503c6078827f15ae009a086c7bd09f63d2405a8f21024609247d387a106fe3ea434d90950a6214dc1dc821505c5026604c805f1f4e17cc13640998f7a026406dc4fb03da14c204cc0890132017c00d85f301f61c9c086874d0d962cfc06d916d05ae07c446b410d811202642f9805f003603ec08685fd0b6e017c59f410d889a2cfa06dcb3f089a16dc2fe874d0d960b5c1e388ec811303dc02f8b3901b603dc04481a681b704347fb8b13029603dc00d810d1e420dfc88b8fa70be60bd434d90950c4616ac06d83310666201a086c0f7011204340d3c9ed08610436116810d01ee006c1ad833b034e0e1438486a907220e1438286cb137e3f342dc875114b9069e116810d01ee006c0d3835b05ea4794526422d821a069c11682f505fe27ba116c0f70e4e0434116801b06b60f1419d83850a3a1c1447c86cb09c626fc7eb88f2878b043407b801b06b60ce43dd83850e121aa407b8391204e2d9a1c8c22d01ee006c2ed844908be18042db8b5e845b069c07b801b021a0d6c58d822d0e4e23fc044887705ea1eec1e28b770b6e409c22f8b64845b29a40d38b1b021a02240dc8876834f2dbc818851d16d1043607b805f1671022604480f6813302242ca809901af006c27d8fd7144628442ed80c3889a144a04cc05f13f9022602f8b390036281c27d8fd706b639ac5898b5f067616dc422405f80be41d4064880a80bf41d405c81471f4e17cc061811702a6099c84a89ed0112161c0f38537161a16b47d48b5b038a168c1dc805f09f60c54341405f8b5a043487d805f000617cc21881110cd201d400181ed07222fc404c840b0fa22c4450489c91166188450240c39f4e000c00d85ad1f5227b413380c30a3a2e8c4898b8b14fa11f457d40c38be617342f687ab0f4a396200dcfa91f4e2afc0c689ed0be6099c2e68fa709d2000c83a818f00361a3c28e85ed1cb21eac46680d71476202c04380c31909006e0c6826713da000c7d3801b0b5a069c11686a1119e28f43108a8e845b235452186211525069e55e86a1156d006e7d389ed031a099c274801b086215545638559151906367d485230036063421981a70b2210c20d3c42d034e08b40c684331f4e40c45508a9905ea1eec466442d831a2864219422d831a069c00d8fa71e42046458686a1109a2abc2688ff7073e2a6c46782f50a8506360d3801b1f4e10b442584c5161a0dfc88b8fa71096063c55589ed01ae0e942ad88cd0a1a1c9c0c68a3b045a2a320d3cfa71545006e0d38fa7158e39ac7d38a991f4e146c2928aa30a3a2b04272801b03ee23343eb8a8c8a4b41cc28e8ac08a473e9c55f41a7834e3e9c5868aaa834f069c0c789ed01ad069e0d3851b9f4e3ea455f41a788460f6c2f98f2102463d2405a82490c66017c7d38479074a16dc27d8edd212a14dc2d383b91bf6069c7054201862608021cfc9ed073d079687e89f503c91466001812a8a2f098c020434386861b9411345159f1e3fe47ca8f55039114462ac80048a0f1dbc82544ff87aa3afc78644f58a6a14fa276c4e9148216fc55d44e98b7216dc51c4395872a16e42df8b9a844316e446041878b6e16e44a3416393ca269a0acc8c90b7e241a01ac33d040a06c437082208007000c01a8137000902666928beb02b232ca001c09920ea03041b8834d030e41d40cc80b5000603e43344099806a0d341148099030e41d405a854b0009026604c808d0182058a26fc27101ca45ca26dc2b5010a450a18bc0eb062d135e04d8bf483af10a40eb438b874e) (q (ReplayFast.packedGroup 6 0x3c9c22480cb1d52026c6868b5f1ec6410c0278d2a808710041f38be11d2e34aa000c03f003209a413080011a6a34b479380d108ca08545f08d310056281c20186171a5e3c942548527206a0a82015c1f903f607cc67f8d1b01863432000c019008a010c2e8826104d23c9c0008f7d1a89000600083fb07c22f9474b8d38800309841348f270436023c63081550056343c04d905f0e261c6435b86b30116000403b8c8d018a2f940f980688137108c3ac8428811f086c065823301822f946808c8d03f214f2021c04508be119401f81ed04c209a47938f2d01a208540118727029a033c0648043011e099c04d40c3845608c41668fc28137119422f899302da2db2047c3fb0c1e0fdc792858917ce06ec2d48020808708545f48c63191e010c1fc860f011e3532021c21517d2010c10d8b5f0856354c11a905b10f60684358408f9e4a1d7c0ec84d90bd204ea022c03f04d2352406880cf0192117c2328bed18ce324c02283fb1aaa009434a40458086086c5af842b1ab208d468386b103d607e468b90411aa900fe130826921c9006601f853109f213bc00c40338fe2030c6918d1d07ce3d0a00cc019006627b41dd4019807e006413084ef13da0eec7bc8b62807f00fc232845f1d6603440a687270046098427783b9077611fc7648535000e078c09e403f81a205340d5845f08ca034400c814d004600fc7d283ba807f00f42038f1702ba0b647d083b91d92407200cc023007e033c064845f08ca066c0cb82d31d660cb409f837700321dc47d08668807f023c81389ed007e05343938261043614c42e8815709c619dc1dc83bb086e11fc33a85510a6a001c0f181a10089023e4f6803f029a409c0b385670136023c05a813f0335059e3e283c1077200f427c815c8137409c01f814d0e4e098410d85510a6a158c2b5809b04521c4481881bf1d32078c01e803317e201162058cab19722f5466380451995026e2b3803f029a008c0ad809b007a00cc09f815d0332138c334415ba04e27b42e883ba807f08cc11582310ade00fc7ad8ef50a56055c06980b501721ca44eb819308e217220abc0c5081a065a0aac25b1d52034a0a8c4ef09f23bac5b183be829b008c0d3413f864a4372096c12d027e15f4369413d822206843f3413b99b20534658412999e233bc1ee8ce882072f345e883f317a504060818101125a147c4ff410185ea0402081c9f30a3e24aa080c1010672040c4938a831269040e81d851f0e0a27a451641019172147c44a40f185fe0bdc4bc84e30a3e2c22061ccd518ee444205fc35d124d02b61ae86c4812f19f4012868280a71cdc3d4402782aa009c0a6815b19ad009e5f3815117ad008e08180270abe008a013c0050046040c04b826904c2099c01380490626175c0bd80ad1ff613342f68dc518a237c40f78058804f0984020808104ce00148348103012e0d9c05f800c8047008c13482671696008c01387270206040404b826904c2030c0298acb12320d6c078405380a6040c0118027025218d41e9826904c2025c0808fd71712030c23f831304023d2451083a90bda0e9409d84c30f560e42094c13d0186098404b8103004609a4094413d80a6030c0118269012e040408180271fae2e24393891b11fa22f418984c30277108c1d2847f1b9630840f781fb03ea36847048ec71ae9014e0618023004e1c9c0818101012e09a413081f71fae2e2423f8053027623f446988bd074a0c4c3fa81330f8e2c9a09dc1f702531514078c33907121c1436087b51cc1014e2a28b75145226dc56589190f7e014c29083391d8a2ee41c4848d0e0a2cbc365868b039e10ac68640c384c209a408081030046009c39380eb04fe2be44888545027502965f88a20804f09a40a240238206025c1308023000a41a40528027001202fe189817d01c21b1409540a58046099c0064023804e099c011898b0046009c39388a1004e05bc13080970202040c7eb8023027a09a419c80c3014a165405f893d1fb624c2052c2610206009c393816f012e04047eb8023027a09a40ab80bf01e20094764810d0252135c18980a502f504f6226899e814b098413485ed0206025c2bd80cf019202940c5813c825303ac08ac4b50a023eba086c6d51ee6004c003817b02ee0c4c08a40f18bda392462483ff021902fe0db848b1e4e14c407881290a02085417180bf0179055e2e981b7050d030e493815712b1008e0b781710046059c06141bd9e4e3df20b3c16f004605c413080970202040c7eb872704d2174c0de81b70bb6244c19c8166837b008c130816f0e4e276446681578b2a055a0dbc69508ae03c40128fb102520b8a023cb8b0bb62ad2011c1710202040c7eb816f0e4e0d745c189011422011c8958aef0c4e0c4c011417184ce27f40818fd702de099c2ca8b3f012e04040818fd702de1c9c1338b4511d60e942db874f15be11fc0298d311ed234ca0b7c0270206099c4c98fd702db2ce419d8b5f02cf0b44501410389f6040a0abc44d0b6e141a096c13f025a0fd41ee8c2e825b308c1f48df8825300641dc83250fb5040e27584fd0205048e24a825906ce0e62083ce591cae17ec721410384d2051401380a90101040627b810281f7040407d8aa88207041c08184f1000904361438513133d041e0868509020d04362968107800a025c8db40ef8a0614ba04cc5030a55) (ReplayFast.packedGroup 6 0x266c843899082371b0c376813711ea0cfc26f82f101ca09c435e86bf0de2046c1b18521058a05840f58a0e82ab164407b407d81ee09ac14184e30616195c340867d0ac23e8403e414d8fe61a02090c01910dd04264c9852116dd006600c84fb1fc20c54084867d0d06184c0af4109800204840a6801902123f8418a8f7f0ac2168c2c280d107aa281a090c263062a006427d86811fc20344000817b0242281c0f381a0829b405400c4109803213ec7f08315061e129c1b781090c26281c340900d0299042600c84fb1fc20c5401684a716260c3c1b790110b5a18dc0848b6f10b6190c6b090e1051a3572084c349061e0cac15184a716260dbc00c84fb1fc20c5424f8faf0a02142c14291bf0212045425c868102623aba084c283029619940a681091a42348c68d8d0b08b6154c3908744821304a408483030df21bdc390874308b634442cc8d2e829b034488841099a9a344c22d82bd0e56336477084b3021234f200cc019076600142908559040d00661358018827302245bc4137829a3a3c0a6813901ee09ac2178fe110ea000c06c850d1f5e04da09cc13901ed05360948b3882731c9c2f985cd1ab616dc2dc8a5c826f098c7f985ed051a050c7a18cda825304dc0448129027226fc3b6870d1daa1cfc4ab413996be27b407b413781ee3ea409480f7029a05545598137029a055407b813914c20e7c28f899a827305340aa8b7502522acc07b8ff7162623d419c81030271055609480f71fee0b1c5898469202a196447a833b02aa21bc09482f50f760e0c5568b710e06147c37386f1049626520aac4e3045a193c3ef84b8827321d427d8138826f2de427181388253053480c8155031e04a410d813682af41c418f829682ab3e9c4c94129829a4064094826114cd04a67d38001025225120a6cb6f029a000452f414d8646053407b8aff16d905365b680f71f8a03dc2778b6d02aa11a428e835f01ee21cc5058b710f120bfc0a6415581ee40545b6414f88c211041da8438829b1eec47a413f81c23eb4208413d894e2c4c0a191468207047c17a817881f7040c07d8cbf0802330207dc3fb07ea3322078c11102860b9c07d80f08277109c65440fb81f604ec0a787488277072c09d8cc507ba330209dc3e7027503ee07d8cf119ce0f84676413b87e632f209ccfd71fee2c4c1b08b5f0ef62db209bc99316da04a62578a5e820f05fc208906a80ab09e41b68054816b0d243e1408f836618b42de813880ff06941bd405786a209a409b80571e423d241bf80331dba19a484e807e80af09a4045804d00ae112c2278365095616fc2518fcc80af09a404584a300ad022e19d834506a5015e09b804d04d205fc0458057011e1474117408f826e0134134817f0116015c047809389563f3428e85bf0431015e1de83cb07e20cec17a84ab012500ce79080571e9100ae7a480b503821c72013d1d90255008e011802b004e00cc61641019f520eea07dc12907e60f9c67240f1828610447a18ca481872be449d81b112a102fe05f85b90b6e272a05fcb890b7e274a05ec2ed051e15e4145409195f2039404840af820e17d42fb85f91ca902ae055825906d20912055c35f06b6088a054c5b90f721a2a04dc33701271edc1c3408f8a3a0912045c09306d5014e2f980531f4e01de000826c80a7146402980698002027a029c06900a60252034cfa7008201a47a480af23121b9c0da805880d3010410283470be6133400a82c32311014e81883d90a3a43ec00a404586b602fa01fc58b110d00ce01583e7187d00ae011802707fa0f94617402788020ffc16a4023972a35b420183ed1c3900660448216800309a413080010032133487240198032000400282611e920dfc05a80b900a601647a480b91e42012c27f9051094a068200cc001000a008c134826104ce0064055800d00120164040824702560bfc36287bb015203840e880a0803310c4006801905fe016200cc00906760e0c38286cb028a26fc23340018002174c00c8edd00320114000814d0e4e09a4130826701f60bfc0138fa9005600fc488402b8036176c5d187bb1225009e1ad835f031a2b5200cc26104d205340008045004e0a1c01980190a62117c015403389c601da015c02b0a6203440678465051a019c5e08be117ce10ac1fb8beb08a62fa2013c0450002174c0a68727004609a413082671e1e115c7d48695161a1dcc0a180bd00d200cc29880d1004a009c88882a5034100ce29380f10cd619bc01940698a5e14b4068866b0cde4442022c00104d201142e98edd1442006c2ed8a22808b3ea4133826104d2000402289fd13da01a203bc51f0f5501a651087770ef600aa022c0010ba60534393826904c2099c787845713da040450840438a8a00fe19c83830e0a1b04416402b808e2e22000c03f003209a41308001089200ac02180451aaa17440af8694808b09a41308f27008a355a027cf27008b2c347be404387b6010c69a81bd1a61010e1ed83f507ba010c79380451efa2fa2022c3ab1d2e34f2021cd5517da3cac6a0402b800200ac6ae83f30086281c22483f30086011413082691e4e1d443ac8b5f0d4a10941198beb03f23412022c26104d23c9c00c80cb01361d445af404388921742015c0010892006469a85d1003209a41308267008601145f0802b13f62754506835b0bf628da022c26104d2)))) (q (q (ReplayFast.packedGroup 6 0x160c6a14061800a0004049802100c20d24188826b028a067431e81ad09ba028413c865703d20f0a050c26b04c643c4050829306f2111c263910681fb0d1c1a288c281430514029818880c3024c0108005000203f40508c7f02323e9c3c880770156128c045800d070a1c140958061013e15e423340618d96412c2d7846d09ba18f4030810b23d61184394843521da070a08cc46d09ba001463f8021000204841228219053e022c25b83890af21c1408c822e8243001463f846d09ba0004290839906aa0e9c89885790e0a0e7408cc50f074103f601081ad03e2053a049c121012605140298005000203f40d68119082503f607e8093028a014c0c94121800a156428b800506220d24049814500a6000424e819d18fe18f40c581af056209bc0cc821902420a7a0ccc52105be0d542e283a681fb024c0a28053000a000407e82630a2e14a40ce8c7f03310676029814e83330d2413c83090c7a06b415982b10bce06bc328818b83160e9c290829e83171a4c0b2c2190a420d5207ec00501260514029800100ee03f41ba816507321484190824482cb051408c81ad025605941ae82df06aa122417f82e082330d04257841e81270014000826b04ca024c29480fd0316003408c812b06ee012429480ab02cb0cec1c487070d7a1c2436c87050d8218f41848a3720d641dc2d780e1010a0ad40d78f570932126c25f84f3086202f403382ff03fa07340b2418b8a5206241db851f047106262908080829f1014290841e81fb001463f81050315024e132826b000a00040498c7f08260d04204841d05221164179851d0d72101421d80fd0315024e00080050332024c0d6802b0233116428e840481270994000800504d606640ce84930116128c1c287030dce024c1a08409083a0a4422c851d100a4234202409384d6128c000808b04ca02540a781191e42024c06ec0dd05f1024e04983d8829f0004135808b04ca124c25183850e0a1b2c0c482ed05de0be414786b90a3a412c14582930b5e2b9c0a74189800209ac04582650926128c1c287030de21b9c0c4809307e2097c1db82c90d222012049c493070a1c2436c87050d961b0428e80930432131c14f8379045e412c23081ff23be019c18d419d84d60b041de851d048a06260f681888333062c0d6819389760b3a0c6c059001a0bcc04a418b883e147c22c418980420994025915b20c61cbc0c4802301ca19bc1d6418581ce0d0a0b9c2ff0f7504d6135800c820b0ddc0cc819b026a030408240d782e6035c06885308307140c2964179816e084a00cc3f9003105c62ca801882df0fec00c416d87ee00620b3c3f30031058e265801882c30fbc00c415f87da00620aec3eb003105561f4801882830f8c00c413f87be006209ec3dd003104e620180188253100400c4123823e0672001c003010101561828054809f182c027410f9542043a071c563081d017e02f80528037006c029402f8a1a1d5c0178a96808726f4010891b1666010c5ac402181c6001414c80e300420bac184812920321a8422b85d304d2022c006812300830e0c38186e7012a010402c8805013d04de2589182825b479404f4021804204a6810829900ed00860108457203e04a48664121868e1e9c742402181c600842738255028a0a64029800d0227020425780011d5500863278457203e0cac19281130042085422b864f20420a6433d812900ed044e8de908880430484275901f064a0cac22b8ed90032038c13e82990c9e008433d8e770946044a094c797041500862bf91bd004217742d14121a03e0c9419584570c9e0954340857f237a168a071c4e308ae193c7d78115161a39e43e94043828a010c11f8fa901c5010e17a818f028a3ea402140e385ea0d8c07187bb1595038e17a83632042147c3dd8bb280e3134400c405d800201cc00283b100ba168405380e304ca3b141d682ed05de0a2c15f828e80bb00141d8800109fa01cc2e684b1017a01c402e81c90b2e105a038c001000a0ec405e84b10b9a01cc6278def03ea363c00084fd00e23d7a08dc00314323fcc0a14075830e058a028c05122021d740a0401382fa0574218400b8016004c03a4109821223c200ec01d08360062089cde11ba20fcc6f54111889a0062084c0e716a903ee0888091003203ec3988b10820f0bfc05e406780ce0062011c4190046006207bc33b052a0a7c461828f06be16fc17f8fcc806f0f5c01b80e5882a04b400c408985c6006203ec3a5003101e636f86c10309019628783470d821b2c1d081832096141403c401982522ce407b807d00ca006409b88f50b5a3ea4083407d822601f42ac8b6e80fb148403280f7003204dc47a881d20da01f2032c12101ee006409b810900ca147c18885ad093e006449784a712f604f2032c06501ca2ba42d6808881cb0394089c0f7003204dc084cfa9027e044465a40e5853216b4084408980322ba41a483111f66282c7a1813c80cb019421f80f7003204dc47a80890862142c7d4852d022621c2044c0f700ca09ac361872501ca3ea409c8089041e2dd2072c0f70d861c940328997041e01f67d4899480cb01f458980f704d604dc47a833f05061b243b686c30dda1af400c84e30532055421880e505e2137c15481af0c4e046c0b38371028e41d47d48faf023204441e78161195a0ae4032911f022a0c040af81a082cf) (q (ReplayFast.packedGroup 6 0x9ac1318001085e277c5208fbb10163f842778acf10a22b2c0208af90ab200fa020c34503620bf407486310536083a01fcad510a22b3c4ef8349094e0c442d68143153e0e4c091832b0cce00ae14e90aa8053098c001834900020c441c9832b03d2189c33885311fae033c06880131f26005e0708ab514761e5446640158006000400a85db002e0d241888fbb072619c41d7402786223eec33891f2802f000413580150bb629ec510800304c6013c7ca8af9036210bc08b8fbb1fc219dc01f82fd1ae100560018263009e045c135800114462ebc53e805f002e08141438f9515f60d9c19e81b1004e0ccc586830b20a600540c88d6e804f0aec0e78f9f19f5005e0018263009e045c2ed8a23094e2ca47cf81cf0002000c2f98b0d20a6370c00ac5b914f900367ab8f4704761bba004c07100ce005a002c5bb02ad000e0028029001a0c1c0a48003004e018423c8001001209941728145096204dc05e805d0ed205c435486050222119a004c005005200340248069004e00242df8529073a14841174009800600a4002800d0092002451b400d80c2000c0348027000210c400a8145096204dc02987690ed61b8c1c69129001a00248f2400d800a00a4184800300d20cdc13c837502560d44791800c802b0994013843100c201a40018381005200140008ff70156005408280f7020e1eea00ac01505de260c145401585fe134c2df84668007000404f8001004e04d4258814500a6001401483450d161da437180030292046411f8fe700fe01042908529045e224c14f40038002009c09a84b100c20d14345876b071a1da43718005005209e4001851704b2042c1ba83511e460c24006c4970405000e0008027026a12c403083450d161da4371814500a60014014827908f208fc1ab8fe7035e000c03f8349060a010405a80bd0ada0d9c7f48055025a174c79b8efa800704d40a28053001a000c1cc400d800a0d440008027026a12c403083450d161da4371814506ae06bc21887670e4a014c01482790a42003418280b5056203840798627205200ac01080148057153432883b68053009c002800100520164045802b06f60d4c1cc85bf1da63e9c029876904b205143718205044e01fc06f80568057016403684c100da00a4013800500023e9c02981450946133c06f81f1005601e406e82f308aa2a54228407986ca0bcc176406d80020164013806d028a0994249907900f216fc04f4079804e119a036c053030e125483c405980d201640148027001a01b44c184ce80db1ae4233405980d2063c014802700b20994177825900120a0422a82f301350166014800d00d212bc0a24029804e000428b826b028a014c0148041828a000c1c5839d074e0d5414487688053000404f80610002009c13584b100b2145c1028145068a1a2c3b486e30e1e0d5c01483670ec21bec37381a3011e3fa42ea85d9012a06d413a82770161009e07e814504d600340508001000a018407e814504d60994230806d00f20d6c0458a37071244ac2d787050c4e1b04013804108823d5c053912920d60cd407082b505d60202053c14506b628dc2d7912b0c4e0a3c1b582ff010300047ab826500c211e40028113018a066c0cb86cf1ac50106000808520ee230c147836b04120bfc0d78265000a032c089402780c2000407e814504d6022c002826508c201b403c835b07121c1436080a1029e28dc2d780a700821104042802680830004030826b01160d6c1c487050d82053c053912b0c4e28dc2d7826508f200147ab8113018a032c07180410612020409582b501c202b2020c35b00822bf4644824319f6316410f809e8227169469483091f3e3f0c30a40a785fe091a03cc2ef04b211bc17f8079009a09ca03cd0a1225101b600080fd028a09ac045846104ca0014799806d04e6096403c81f10056097c28e822280f3121c23d8009015a28dc1c480e10e0a0c4c3608121043a4712036c00501fa0514135800100da038403c8f3301160d6c1c487050d8241ac095407981fa04d40a2406d81fa0514135800d0002001407e814508c209ac0458f3302260814132806d012a0c1c29480ab024204aa036c113000203f40a2826b00c2001403c80fd028a09ac1608005057600042308265062601b47ab8073014e0ab488840a78c22067c22040739d8a3e7c053406d80020994002831300da11840308479065e0ad431b823700e617bc3c68ec5014f42640724073800e01bc3e4406d80e6029c03685a11eae3fec5f8407986c23ccc045846100f20a3c17990790c121ffc18985af0c4e1c1415a86df035e3d5c8a9912e80f30aec102808b08c211e4189882700f21c140c68ee480f31b7c3658f390c4e0ad403c80850351048651b8389225616bc382862709b601e2089c005000203f40a282650242044c1b241218a5201240b24113800a000407e814504d60d4c176831304ca0aec17981cf02ea367a07ec0fd0b7201a207ec1130002014c07e835306aa1484288821881fb048411f8053000a03f424e836106ce14a41cd414f851e449c19a40fd8242028400080fd022600340a78004825b1dac1c6812d1fd2176c14f912706f1053e345823f00a617cc2ac812d099a3fa2096c2df0a420a4a089c05302250486090805301010486000811906ba04b208cc5170019042e153912706f9028602680048127) (ReplayFast.packedGroup 6 0x444405f8beb1aa604e46a740178862000c00b80cf1fc1005e2188023002d009e076875680470d2c0014017800610c400a84fb02f6003c006901500ee004c06a80b701a6119400184fb0026405404b84910071005600d801700060034000802708d240547819027068e10c400a80230066021c52940338006009c781801b202a10c40068001002e11a48138347002a2cfc011c02305fe002453a80871705008e5088087139a01f401b40158006009c00d90151e0600cc00b83471f4e008c00a84d50cb50056011801b0029008e001802708d22bfc781801b202a10c40199027002e3e9c006800100920ddc0cd805b018a03040114049821e0124025404f85fe0022025c7bf14b6147452a4049821e16fc025880d02fe012428e8109155208141a14049954a01245a7404b821e1efc5834049840a0612011cc5f18c205545e0401b93da000a00bc0030002006c00b88c28037000c4f680230092006c48840498006005e00b87888047000c234878900463e9c00680491cd610c4475804b05fe22d2025c3cd0096026c4654049800611a43c480231f4e003480a8aff08620124475891300961474467404b8d722402024c04911620bdc471404985fe0bd445740279f4e009a011c00303da174401180db0005008e0018fa703da012c79080230067000c3d08f21009607b40198fef0da2456c284862322ee0392011c7a11dba00847fb8531018e008a013c00d00ed008e79386690045006e013801a808f056446185bb04410106006800100f629642dc85bf171100fe19c81d4807334dc6a8801917dd00de69b8d4b1d921fbc6ab812917dd00d6280814c805b069c123402b85ba0b6a011c02301ca13bc1df40299a9634dc0b3813d0126355a013c5f3001a08fc03b40178006143406780c91429005659f800d800627b4000801504d6000c217880b14f63eec2778fe1161a00341318431002e0d347c68fad1fe62c9c046877d0236021406080cb01c201cc0138af904e20bc401a8a20804f3fcc28680d91f5a0d3418884631fd6018c195858300563dec0524017800600542178fe1086209ac5c48001101629ec7dd84ef161a005c06580c5001601443f79075226a009c1a4831108e600c2013cf5515f20244684813b018606c45764017800600542178fe108623eec277880b161a09ac00080171ef2476c1e9803701ca009c07d4017800600542178fe1086209ac00085cd1f7613bc4058b0d04c6034c00b8f5707720eec76484370a6a15ac0038b4303c6051c2d6866915f20244185847717e202fa00bc00304c609ac5868015085e3eec40580010b9a034c00b861d1fc210c4277800d01ca00a42d680b901f500a62e68075008d005e5c484ef031e2d0c1dd8428802b0054014805f001a09ac00182630002005c068845f0b9a061c01685ed009e3c9c1b98ff70ab243fc0e2838f125500b602f8040802f005402f8003001a09ac13180010a6203bc00b80cb005a17340c3804700062c3400b853109de098c02f80ef019600b43f78fe10862000413585cd1f26202c05785ed02a63fdc2ac803e802f000c29884ef01de202c02f8b0d04d6098c00080390b9a005c04e802c8073000c077880b002a017c586800d04d6098c00080391e8e061c02380e51e4a02ba023c04f0083045c07a8d588073017c0ad803916c5005600189ed0029005e27a90531fa2005a016c50b08be1bbc221856702a100560168521002900b6001811704c63fdc1b990ff0ab23ea406c802102a600a402f8b0d04d600040278f27038a0ee401680d11fc214c4218803f8cde03c2016c5cd005a00ee0d080be805b0e3c4f8401584d600042e68003161a098c1ca80150bda00b471f80cf1f26320c53e80b3171500b60888b8a802b00340148003161a098c0008b29002a29f451184a7061605c457d851503623622014c003161a0034135826300020aec01484e300423e8440590f113da03442e685ed005a0e5401d8015008e288c5d1838f00fa073c7ab8da2807737040e78a22805b176c0168171039e36f46db8c091d9200646d2402d8bb6173405f8e58805300a402f8001129200a402f89330006017c01485b905762c3400681cf005a04444f6899e805b000c5868171005a000c586826b04c600042e684f520a6117c0f08dae805b05c402f800d04d6098c001802d019e03447c988a1007617144d8403b82a60dcc87f80251b7500b671d8f9f1b6100a628f82bb00062c34006826b04c6000453b87b3143a0d142dc81cf01522ea44f6811706e643fc2e6804f1b75005e1e880e4801b000c1358263000200fc00680211432202c4f680cf0b9a13b42478e59008e28ec8278c84801b098c5608003161a09ac1318001001a3f8418a84fb01a2117c7d1802d02fa189c00b400d84c6212c0018b0d04c6058c006802913b2000c020826300022afc54684ef036200ec6c3404184c6000451d402984c61aac546400d807e017c0018b0d04c600041a484a706221564014814307260cac01586270c7a0104006851d13c101064ed817112ba047467b400d8ab2098c000800d0a3a290a006c003161a019c01f8171005209ac00085b9001a034422f85cd188d00ae015867a801b000c0778531007e16e41a2834906220e4c1958b0d02c6098c000868d0ece1c9489190290902038403e816b0cbe0034465403f8006))) (q (q (ReplayFast.packedGroup 5 0x2be42aa8018803b001c00a8001003a25043558018803b001c00a801113521aac0dc843d12ed005e00b8015001a000c00e80231139007600b801f004209e400e80151141007600380150002000c0268c7f02d60d443ad80751352038404280cf019613148c187670ed21c9437184850906189c1d182b1035e067c112801d128e13e403e4021802a001c00f80030042008e28686cd0eb5008624f814b0286226c17a811f19c5007e184801f000e00540008003019a22a446181b91135007e006807706120bac24f8015000219bc0ca879f20f201d4026851d03a5005e0038015001e005c0738019802226a2009c01500260c2449540178032005400080168033001c17f84450631005e49d81811249004e00380150002038407389a90c7a42da008cfa90005001e001800709f600b2003c0031fae001a007c015001a262a003c00d000610c40078019002e004400f803908ca034423480c900ee04cc0758007008200847538012804302243b8802280273ec47928f8b05d1001e00383d3011200f41868012803f000c2988003001a119406884690192009403b83751fee0c343b1824d04ba07742d18561012d0046001800d0a1a00847c68757004e0c9c07c9015061a01dc0ed80b7003e060c00840218f1e000c06280cb01a201bc0358f8d004e026400f83290105006600780030862006427d806b01a2032c0628003000208b404c80210492206c0934021860e09e40418213065a0ca4018816922290066218800f060e005c0bd8013025e049407f881b0072003400180cf08d201dc0c18178802f00d4218400f800610c427d8431001e2984001400f8006003c015800f002e000c218901501ae3e8400c8025021a045200cc0031f424054010831301ae00042e68015006600640208047017e1f443cf8747014500ce06b80010b9a3d5c76883bb077205dc00385351d863ab401d80238092008c0ae81611881008e61881391c49003e00b8431006e000c01c80330f3a000423485cd01a200540068313062e01040078fa90045003e0bb800f020100ce0008003007211a42e6800d01a20c4c18b80410032160c0194049988e391c0af8e28807314c400140378abe000a01ac4fb000500ce5f78d370282350a00cc019188230940b68c468033006470581391c2100660b780191c8d008e76880231862310409f8c248047008c705815f1bf5008e00c81411c49005e0018431002e008c015c46509c1008e0018fe10006003480a807709f603440bd80130262008c0f282511d2600ac12785410a6a17042c2867f055618fa011c00309f6034480a8faf012e00d433280d10002000c80a85cd09f6) (ReplayFast.packedGroup 4 0xfc003801b144a0bfc00c401b8f76449c02787930d823fdc3829131145d006600b8015001e00241328549000200fc00383830e0a1b048948b9c800b005c0018fc50009004e132800b002a003c0048013000d002e00780091739001600a80070012003c006800b0002000c00c8ff71fae0e5c02180050482003c00a8009072e001c3c987ba800b29fc48a8b2b171a0bd400240198012003c5ce800f002a002433080010016001c01f83890e0a1b048938252802f0024006800f168d002e0018b0d0012003c5ce800700e2002c5f380671439004e2a487bb1219003e00780031f8a003c00180131fae000c29880010b9a001c00184651aa201c40518d5a80273e84001400f89c6000a005c0070296000c065800b005d002628f8009002a006c4504009803a001c00783390026147c00b8265002a00644d484c502061eec00483c906b61ddc4aa84ad12a50076003800f0672004c28f801704ca000c23480150002011449287bb070641c44d48705126213bc0324013801e001c17d82f505fe005400e91290a3e005400189a9125213bc009906a803b0bfc17a86c10e0a147c4958ff7226224f200dc0170cb2000a007c51f001d00660018fdf002f147c00b8007002a0004007801b00ea00641af80ba8033000400a8017003601d40078007003a)) (q (ReplayFast.packedGroup 2 0x600c8001002e00fc002800f0012001c00a8003002626a449b84f9009d004e00c8013002e003c004800706ba006c51681731765006e00b835d003200040038009001e479405680e714fd006600780091219004e00b80070012003c00c88b905fe004a00cc005000613e400b8015001e002413285490002) (ReplayFast.packedGroup 1 0x88009001e00345a38003000200140078007009a1d6c06784f9056e00a2003c00f00122bd4005831d000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22805 : (runProg 6 (evenMask 217) (s22805,get4 s22805 0) p22805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h62 h64 h72 h80 h84 h88 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s22805 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4678,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1014 u24 24),(R Z5368 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1837,Z6810,Z1837,Z1837⟩,⟨(R (R Z2864 u24 24) u64 64),Z7741,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5029 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z5489,Z1304,Z1304⟩,⟨(R (R Z2157 u41 41) u46 46),(R (R Z7021 u64 64) u128 128),(R (R Z2157 u41 41) u46 46),(R (R Z2157 u41 41) u46 46)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z500,(R (R Z5157 u39 39) u103 103),Z500,Z500⟩,⟨(R Z1437 u60 60),Z5643,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2314 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3613⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5251,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1606,Z5785,Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4929 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5393 u39 39) u84 84) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),Z6841,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z5065 u39 39) u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨Z2197,Z7153,Z2197,Z2197⟩,Z3318⟩,⟨⟨Z536,Z5186,Z536,Z536⟩,⟨(R u29 Z1477 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u47 (R u45 Z2398 45) 47),(R (R Z7437 u16 16) u80 80),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5278,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5819 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2671 124),Z7590,(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R (R (R Z4282 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨Z87,Z4960,Z87,Z87⟩,⟨Z1160,Z5427,Z1160,Z1160⟩,⟨Z1973,Z6864,Z1973,Z1973⟩,⟨Z2999,(R (R Z7811 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5093,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1370,(R (R Z5560 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2243,Z7251,Z2243,Z2243⟩,Z3452⟩,⟨⟨Z560,Z5209,Z560,Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5720,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3773⟩,⟨⟨Z929,Z5303,Z929,Z929⟩,⟨Z1763,(R (R Z6716 u16 16) u80 80),Z1763,Z1763⟩,⟨Z2757,Z7623,Z2757,Z2757⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5466,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u72 Z2072 72),(R (R Z6938 u16 16) u80 80),(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z3044⟩,⟨⟨Z459,Z5126,Z459,Z459⟩,⟨Z1408,Z5603,Z1408,Z1408⟩,⟨Z2273,Z7351,Z2273,Z2273⟩,Z3530⟩,⟨⟨(R Z586 u16 16),Z5230,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1564 29),Z5756,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3873⟩,⟨⟨(R Z984 u84 84),(R Z5339 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,(R (R Z6783 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2822,(R (R Z7711 u64 64) u128 128),Z2822,Z2822⟩,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4908,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1051 29),(R Z5375 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,Z6814,Z1854,Z1854⟩,⟨Z2872,Z7748,Z2872,Z2872⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z5035 u39 39) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1316,Z5502,Z1316,Z1316⟩,⟨Z2170,(R (R Z7068 u16 16) u80 80),Z2170,Z2170⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z504,Z5164,Z504,Z504⟩,⟨(R u124 Z1443 124),Z5657,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3617⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5257,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5792 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z7552,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4936,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),(R Z5399 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1940,(R (R Z6847 u64 64) u128 128),Z1940,Z1940⟩,⟨(R u62 Z2952 62),Z7782,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z292,Z5069,Z292,Z292⟩,⟨Z1350,Z5541,Z1350,Z1350⟩,⟨Z2217,Z7180,Z2217,Z2217⟩,Z3335⟩,⟨⟨Z543,(R Z5195 u84 84),Z543,Z543⟩,⟨(R u93 Z1486 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5285 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5827 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2719 113),Z7598,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4967,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1171 u24 24),(R (R Z5435 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2030,Z6870,Z2030,Z2030⟩,⟨(R u124 Z3028 124),Z7819,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5098,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1384,Z5567,Z1384,Z1384⟩,⟨Z2249,Z7266,Z2249,Z2249⟩,Z3458⟩,⟨⟨Z564,(R (R Z5214 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1527 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3817⟩,⟨⟨(R Z933 u84 84),(R Z5317 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),Z6743,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2781 u126 126),Z7688,(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R (R Z4523 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5007,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5472,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u72 Z2076 72),Z6954,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u124 Z3082 124)⟩,⟨⟨Z475,Z5133,Z475,Z475⟩,⟨Z1412,Z5611,Z1412,Z1412⟩,⟨Z2277,Z7356,Z2277,Z2277⟩,Z3540⟩,⟨⟨Z593,Z5237,Z593,Z593⟩,⟨(R u29 Z1568 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3877⟩,⟨⟨Z991,(R Z5345 u84 84),Z991,Z991⟩,⟨Z1825,(R (R Z6787 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2835,Z7718,Z2835,Z2835⟩,(R (R Z4627 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4916,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z6830,Z1863,Z1863⟩,⟨(R u88 Z2879 88),Z7754,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u72 Z277 72),Z5050,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1323,Z5516,Z1323,Z1323⟩,⟨Z2182,(R (R Z7077 u16 16) u80 80),Z2182,Z2182⟩,(R u47 Z3228 47)⟩,⟨⟨Z508,(R (R Z5168 u39 39) u103 103),Z508,Z508⟩,⟨(R u124 Z1452 124),Z5663,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2362 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3632⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5268,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u88 Z1643 88),Z5798,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2617 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4942 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1132 88),(R Z5408 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1954,Z6851,Z1954,Z1954⟩,⟨(R u62 Z2965 62),(R (R Z7795 u64 64) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z314,(R Z5077 u84 84),Z314,Z314⟩,⟨Z1355,Z5546,Z1355,Z1355⟩,⟨Z2225,(R (R Z7196 u16 16) u80 80),Z2225,Z2225⟩,Z3352⟩,⟨⟨Z547,(R Z5199 u84 84),Z547,Z547⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5693,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z7447 u16 16) u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3756⟩,⟨⟨Z894,(R (R Z5291 u39 39) u103 103),Z894,Z894⟩,⟨Z1751,Z5838,Z1751,Z1751⟩,⟨(R u62 Z2736 62),Z7607,(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4975,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1179 88),Z5455,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2047,(R (R Z6880 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u124 Z3032 124),(R (R Z7831 u64 64) u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5110,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1391,Z5577,Z1391,Z1391⟩,⟨Z2257,(R (R Z7286 u64 64) u128 128),Z2257,Z2257⟩,Z3493⟩,⟨⟨Z569,Z5218,Z569,Z569⟩,⟨(R u93 Z1532 93),Z5733,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z2522,Z2522⟩,Z3830⟩,⟨⟨Z943,(R Z5322 u84 84),Z943,Z943⟩,⟨(R Z1812 u103 103),Z6756,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2786 u126 126),(R (R Z7696 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4565⟩⟩,⟨⟨⟨Z182,Z5014,Z182,Z182⟩,⟨(R u29 Z1255 29),Z5476,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6989,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3092 124)⟩,⟨⟨Z489,Z5147,Z489,Z489⟩,⟨Z1416,Z5620,Z1416,Z1416⟩,⟨Z2281,Z7371,Z2281,Z2281⟩,Z3572⟩,⟨⟨Z601,Z5241,Z601,Z601⟩,⟨(R u93 Z1582 93),Z5768,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3881⟩,⟨⟨Z998,(R (R (R Z5355 u39 39) u84 84) u103 103),Z998,Z998⟩,⟨Z1829,Z6793,Z1829,Z1829⟩,⟨(R Z2839 u103 103),(R (R Z7729 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4634 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4925,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R Z5386 u84 84),Z1091,Z1091⟩,⟨Z1869,Z6836,Z1869,Z1869⟩,⟨(R u49 Z2895 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z284 72),Z5060,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1330,(R (R Z5524 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2186,(R (R Z7094 u64 64) u128 128),Z2186,Z2186⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z512,Z5174,Z512,Z512⟩,⟨(R u29 Z1468 29),Z5668,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u47 (R u45 Z2385 45) 47),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3641⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z5272,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5810,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2652 u60 60),Z7581,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4952,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z5422,Z1139,Z1139⟩,⟨Z1967,Z6856,Z1967,Z1967⟩,⟨(R u124 Z2986 124),(R (R Z7802 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z5082 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1359,Z5554,Z1359,Z1359⟩,⟨(R Z2238 u111 111),(R (R Z7226 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3430⟩,⟨⟨Z555,(R Z5203 u84 84),Z555,Z555⟩,⟨(R u29 Z1503 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩,⟨⟨Z907,Z5297,Z907,Z907⟩,⟨Z1759,Z5849,Z1759,Z1759⟩,⟨(R u62 Z2749 62),(R (R Z7617 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4987,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,Z5460,Z1190,Z1190⟩,⟨Z2068,(R (R Z6933 u16 16) u80 80),Z2068,Z2068⟩,⟨Z3037,(R (R Z7845 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z441 65),Z5117,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5590 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2269,(R (R Z7301 u16 16) u80 80),Z2269,Z2269⟩,Z3512⟩,⟨⟨Z579,Z5226,Z579,Z579⟩,⟨(R u29 Z1554 29),Z5739,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3857⟩,⟨⟨Z962,(R (R (R Z5332 u39 39) u84 84) u103 103),Z962,Z962⟩,⟨(R Z1817 u103 103),(R (R Z6778 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2794,Z7702,Z2794,Z2794⟩,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5021 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R Z7000 u64 64) u128 128),Z2136,Z2136⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z496,Z5151,Z496,Z496⟩,⟨Z1424,(R (R Z5628 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u124 Z2285 124),(R (R Z7391 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3586⟩,⟨⟨Z615,Z5247,Z615,Z615⟩,⟨(R u93 Z1592 93),Z5775,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2587 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z1005,(R Z5362 u84 84),Z1005,Z1005⟩,⟨Z1833,Z6803,Z1833,Z1833⟩,⟨Z2846,Z7735,Z2846,Z2846⟩,(R (R Z4648 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1042,(R Z5369 u84 84),Z1042,Z1042⟩,⟨Z1838,Z6811,Z1838,Z1838⟩,⟨(R (R Z2865 u24 24) u64 64),Z7742,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z5030 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1307,Z5490,Z1307,Z1307⟩,⟨(R (R Z2158 u41 41) u46 46),Z7027,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z501,Z5159,Z501,Z501⟩,⟨(R Z1439 u60 60),Z5646,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5252,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5789 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2604 113),Z7546,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4930,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z5396 u39 39) u84 84) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,Z6842,Z1924,Z1924⟩,⟨(R u113 Z2934 113),Z7776,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z289 72),Z5066,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1346,(R (R Z5534 u39 39) u103 103),Z1346,Z1346⟩,⟨Z2198,(R (R Z7166 u64 64) u128 128),Z2198,Z2198⟩,Z3325⟩,⟨⟨Z539,Z5189,Z539,Z539⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5681 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2435,(R (R Z7438 u16 16) u80 80),Z2435,Z2435⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5279,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R Z5822 u39 39) u103 103),Z1712,Z1712⟩,⟨(R Z2677 u84 84),Z7592,(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4961,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z5430,Z1167,Z1167⟩,⟨Z1974,Z6865,Z1974,Z1974⟩,⟨Z3018,(R (R Z7814 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z5094 u39 39) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1375,(R (R Z5561 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2244,Z7257,Z2244,Z2244⟩,Z3454⟩,⟨⟨Z561,Z5210,Z561,Z561⟩,⟨(R u29 Z1508 29),Z5721,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3797⟩,⟨⟨(R Z930 u84 84),Z5306,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z6726,Z1765,Z1765⟩,⟨Z2763,(R (R Z7626 u64 64) u128 128),Z2763,Z2763⟩,Z4498⟩⟩,⟨⟨⟨Z139,Z5001,Z139,Z139⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5467,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2073,(R (R Z6940 u16 16) u80 80),Z2073,Z2073⟩,Z3051⟩,⟨⟨Z465,Z5127,Z465,Z465⟩,⟨Z1409,Z5604,Z1409,Z1409⟩,⟨(R u124 Z2274 124),(R (R Z7352 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3531⟩,⟨⟨(R Z588 u16 16),Z5231,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1565 29),Z5757,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z7490,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3874⟩,⟨⟨(R Z985 u84 84),(R Z5342 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,(R (R Z6784 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2828,Z7713,Z2828,Z2828⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R Z5376 u84 84),Z1065,Z1065⟩,⟨Z1856,Z6815,Z1856,Z1856⟩,⟨(R u88 Z2873 88),Z7749,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z270 u8 8),Z5038,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1317,Z5505,Z1317,Z1317⟩,⟨Z2175,(R (R Z7069 u16 16) u80 80),Z2175,Z2175⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z505,(R (R Z5165 u39 39) u103 103),Z505,Z505⟩,⟨(R u124 Z1446 124),Z5658,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3618⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5260 u39 39) u103 103),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5795 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4938 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1122 88),(R Z5403 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1943,Z6848,Z1943,Z1943⟩,⟨(R u62 Z2953 62),(R (R Z7786 u64 64) u128 128),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z293,Z5072,Z293,Z293⟩,⟨Z1352,(R (R Z5543 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2218,(R (R Z7188 u16 16) u80 80),Z2218,Z2218⟩,Z3337⟩,⟨⟨Z544,(R Z5196 u84 84),Z544,Z544⟩,⟨(R u93 Z1489 93),Z5687,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7444 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5286 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R (R Z5828 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2720 113),Z7602,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4971 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),Z5439,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2041,(R (R Z6873 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u124 Z3029 124),Z7823,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5106,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1385,Z5568,Z1385,Z1385⟩,⟨Z2251,(R (R Z7271 u64 64) u128 128),Z2251,Z2251⟩,Z3460⟩,⟨⟨Z565,Z5215,Z565,Z565⟩,⟨(R u93 Z1528 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3823⟩,⟨⟨Z934,(R Z5318 u84 84),Z934,Z934⟩,⟨Z1799,(R (R Z6749 u16 16) u80 80),Z1799,Z1799⟩,⟨(R Z2782 u126 126),Z7690,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4555⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5008,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5473 u39 39) u103 103),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R Z2077 u103 103),(R (R Z6958 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u124 Z3086 124)⟩,⟨⟨Z478,(R (R Z5140 u39 39) u103 103),Z478,Z478⟩,⟨Z1413,Z5612,Z1413,Z1413⟩,⟨(R u124 Z2278 124),(R (R Z7361 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3564⟩,⟨⟨Z594,Z5238,Z594,Z594⟩,⟨(R u29 Z1569 29),(R (R Z5763 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),Z7513,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3878⟩,⟨⟨Z992,(R Z5347 u84 84),Z992,Z992⟩,⟨Z1826,(R (R Z6788 u16 16) u80 80),Z1826,Z1826⟩,⟨(R Z2836 u103 103),(R (R Z7722 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4630 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4917,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z5383 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z6831,Z1866,Z1866⟩,⟨(R u88 Z2885 88),(R (R Z7758 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z281,Z5053,Z281,Z281⟩,⟨Z1327,Z5520,Z1327,Z1327⟩,⟨Z2183,(R (R Z7078 u16 16) u80 80),Z2183,Z2183⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z509,(R (R Z5171 u39 39) u103 103),Z509,Z509⟩,⟨(R u124 Z1455 124),(R (R Z5664 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2364 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3635⟩,⟨⟨Z767,(R (R Z5269 u39 39) u103 103),Z767,Z767⟩,⟨(R (R Z1655 u80 80) u128 128),Z5802,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2628,(R (R Z7565 u64 64) u128 128),Z2628,Z2628⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4943 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1133 88),(R Z5411 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1956,Z6852,Z1956,Z1956⟩,⟨(R Z2970 u60 60),Z7797,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z317,(R Z5078 u84 84),Z317,Z317⟩,⟨Z1356,Z5547,Z1356,Z1356⟩,⟨Z2235,(R (R Z7197 u16 16) u80 80),Z2235,Z2235⟩,Z3359⟩,⟨⟨Z548,(R (R (R Z5200 u39 39) u84 84) u103 103),Z548,Z548⟩,⟨Z1500,Z5694,Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3759⟩,⟨⟨Z896,Z5292,Z896,Z896⟩,⟨Z1753,Z5839,Z1753,Z1753⟩,⟨(R u62 Z2743 62),(R (R Z7611 u64 64) u128 128),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4978,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1180 88),(R (R Z5456 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6882 u64 64) u128 128),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3033 124),Z7833,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5111,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1393,Z5580,Z1393,Z1393⟩,⟨Z2260,(R (R Z7291 u64 64) u128 128),Z2260,Z2260⟩,Z3495⟩,⟨⟨Z573,Z5222,Z573,Z573⟩,⟨(R u93 Z1534 93),Z5734,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3847⟩,⟨⟨Z945,(R Z5323 u84 84),Z945,Z945⟩,⟨(R Z1813 u103 103),Z6758,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2787,Z7698,Z2787,Z2787⟩,Z4567⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5015,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1261 29),Z5480,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z491,Z5148,Z491,Z491⟩,⟨Z1418,Z5621,Z1418,Z1418⟩,⟨(R u124 Z2282 124),(R (R Z7376 u64 64) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3581⟩,⟨⟨Z611,Z5242,Z611,Z611⟩,⟨(R u93 Z1583 93),Z5769,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2578 49),Z7522,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4062⟩,⟨⟨Z999,(R Z5357 u84 84),Z999,Z999⟩,⟨Z1830,Z6795,Z1830,Z1830⟩,⟨Z2840,(R (R Z7731 u64 64) u128 128),Z2840,Z2840⟩,(R (R Z4635 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4926,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5389 u84 84),Z1095,Z1095⟩,⟨Z1870,(R (R Z6838 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2921 113),Z7769,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z5061,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1333,Z5526,Z1333,Z1333⟩,⟨Z2187,(R (R Z7127 u64 64) u128 128),Z2187,Z2187⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z518,Z5179,Z518,Z518⟩,⟨(R u29 Z1470 29),Z5671,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R (R Z7434 u16 16) u80 80),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3642⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z5273,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5813,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2659 124),Z7582,(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4957,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5423 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1968,Z6857,Z1968,Z1968⟩,⟨(R u124 Z2987 124),Z7803,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z5083 u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1360,Z5555,Z1360,Z1360⟩,⟨(R Z2240 u111 111),Z7243,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3433⟩,⟨⟨Z556,(R Z5204 u84 84),Z556,Z556⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5712,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2509 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3765⟩,⟨⟨Z908,Z5298,Z908,Z908⟩,⟨Z1760,Z5853,Z1760,Z1760⟩,⟨Z2750,Z7618,Z2750,Z2750⟩,(R (R Z4438 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4992,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5463,Z1193,Z1193⟩,⟨(R u72 Z2069 72),(R (R Z6935 u16 16) u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3038,(R (R Z7847 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5119 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5593,Z1402,Z1402⟩,⟨Z2270,(R (R Z7303 u16 16) u80 80),Z2270,Z2270⟩,Z3517⟩,⟨⟨Z580,(R (R Z5227 u39 39) u103 103),Z580,Z580⟩,⟨(R u29 Z1555 29),Z5743,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3861⟩,⟨⟨Z979,(R Z5333 u84 84),Z979,Z979⟩,⟨Z1818,(R (R Z6779 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2796,(R (R Z7704 u64 64) u128 128),Z2796,Z2796⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5023,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R (R Z7008 u64 64) u128 128),Z2150,Z2150⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z497,Z5152,Z497,Z497⟩,⟨Z1425,(R (R Z5631 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u124 Z2287 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3589⟩,⟨⟨(R Z616 u80 80),Z5248,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z5778,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7532,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4106⟩,⟨⟨Z1009,(R Z5363 u84 84),Z1009,Z1009⟩,⟨Z1834,(R (R Z6805 u64 64) u128 128),Z1834,Z1834⟩,⟨Z2852,Z7736,Z2852,Z2852⟩,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z5373 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z6812,Z1847,Z1847⟩,⟨(R (R Z2866 u24 24) u64 64),Z7744,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z247,(R (R Z5031 u39 39) u103 103),Z247,Z247⟩,⟨Z1309,Z5494,Z1309,Z1309⟩,⟨(R (R Z2159 u41 41) u46 46),(R (R Z7030 u64 64) u128 128),(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z502,Z5160,Z502,Z502⟩,⟨Z1440,Z5649,Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z5253,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5790 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7547,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4932,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),(R Z5397 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1936,Z6843,Z1936,Z1936⟩,⟨(R Z2942 u125 125),Z7777,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z290,Z5067,Z290,Z290⟩,⟨Z1347,Z5536,Z1347,Z1347⟩,⟨Z2209,(R (R Z7173 u16 16) u80 80),Z2209,Z2209⟩,Z3328⟩,⟨⟨Z541,(R Z5193 u84 84),Z541,Z541⟩,⟨(R u93 Z1484 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7439 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5280,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R (R Z5823 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2682 49),Z7593,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4962,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),Z5432,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R (R Z6868 u64 64) u128 128),Z1975,Z1975⟩,⟨(R Z3023 u60 60),(R (R Z7816 u64 64) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5096,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1381,(R (R Z5562 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2246,Z7259,Z2246,Z2246⟩,Z3455⟩,⟨⟨Z562,Z5212,Z562,Z562⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5725 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2514 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3799⟩,⟨⟨(R Z931 u84 84),Z5309,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1788 u39 39),Z6739,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2770,(R (R Z7629 u64 64) u128 128),Z2770,Z2770⟩,Z4510⟩⟩,⟨⟨⟨Z141,(R (R Z5004 u39 39) u103 103),Z141,Z141⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5468,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u72 Z2074 72),(R (R Z6941 u16 16) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3080 124)⟩,⟨⟨Z471,Z5128,Z471,Z471⟩,⟨Z1410,(R (R Z5609 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2275,Z7353,Z2275,Z2275⟩,Z3533⟩,⟨⟨(R Z590 u16 16),Z5234,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1566 29),Z5760,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩,⟨⟨(R Z986 u84 84),(R Z5343 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1823,(R (R Z6785 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2831,Z7715,Z2831,Z2831⟩,(R (R Z4622 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z5378 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R (R Z6817 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u88 Z2876 88),Z7750,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u72 Z275 72),Z5043,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1321,(R (R Z5513 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2177,(R (R Z7074 u16 16) u80 80),Z2177,Z2177⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z506,(R (R Z5166 u39 39) u103 103),Z506,Z506⟩,⟨(R u124 Z1449 124),Z5659,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2359 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5262,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5796,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),Z7557,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4939 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1124 88),(R Z5404 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z1945 u37 37) u46 46),Z6849,(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨(R u62 Z2963 62),(R (R Z7790 u64 64) u128 128),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z298,(R Z5075 u84 84),Z298,Z298⟩,⟨Z1353,Z5544,Z1353,Z1353⟩,⟨Z2219,(R (R Z7191 u16 16) u80 80),Z2219,Z2219⟩,Z3339⟩,⟨⟨Z545,(R Z5197 u84 84),Z545,Z545⟩,⟨(R u93 Z1490 93),Z5688,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z7445 u16 16) u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5287 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R (R Z5831 u39 39) u103 103),Z1749,Z1749⟩,⟨(R Z2731 u125 125),(R (R Z7604 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4973,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),Z5444,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2042,Z6874,Z2042,Z2042⟩,⟨(R u124 Z3030 124),(R (R Z7826 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z5107 u39 39) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1388,Z5572,Z1388,Z1388⟩,⟨Z2253,(R (R Z7277 u64 64) u128 128),Z2253,Z2253⟩,Z3488⟩,⟨⟨Z567,Z5216,Z567,Z567⟩,⟨(R u93 Z1529 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3827⟩,⟨⟨Z936,(R Z5320 u84 84),Z936,Z936⟩,⟨Z1800,Z6754,Z1800,Z1800⟩,⟨(R Z2784 u126 126),Z7691,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨Z176,Z5011,Z176,Z176⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5474,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u109 Z2110 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3087 124)⟩,⟨⟨Z486,Z5142,Z486,Z486⟩,⟨Z1414,Z5613,Z1414,Z1414⟩,⟨Z2279,Z7362,Z2279,Z2279⟩,Z3566⟩,⟨⟨Z595,(R (R Z5239 u39 39) u103 103),Z595,Z595⟩,⟨(R u93 Z1580 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z7516,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3879⟩,⟨⟨Z993,(R Z5348 u84 84),Z993,Z993⟩,⟨Z1827,(R (R Z6789 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2837 u103 103),Z7724,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4631 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4921 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z5384 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z6833,Z1867,Z1867⟩,⟨(R Z2887 u128 128),(R (R Z7762 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z282,(R Z5057 u84 84),Z282,Z282⟩,⟨Z1328,Z5521,Z1328,Z1328⟩,⟨Z2184,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2184,Z2184⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨Z510,Z5172,Z510,Z510⟩,⟨(R u124 Z1458 124),Z5666,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2381 u126 126),(R (R Z7418 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3637⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5270,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1659,Z5806,Z1659,Z1659⟩,⟨Z2647,Z7578,Z2647,Z2647⟩,(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4947 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1134 88),(R Z5414 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1957,Z6853,Z1957,Z1957⟩,⟨(R u124 Z2975 124),Z7798,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1357,(R (R Z5551 u39 39) u103 103),Z1357,Z1357⟩,⟨(R Z2236 u111 111),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3372⟩,⟨⟨Z550,(R Z5201 u84 84),Z550,Z550⟩,⟨(R u29 Z1501 29),Z5701,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩,⟨⟨Z897,Z5293,Z897,Z897⟩,⟨Z1755,Z5843,Z1755,Z1755⟩,⟨(R u62 Z2745 62),Z7613,(R u62 Z2745 62),(R u62 Z2745 62)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4981,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1181 88),Z5458,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z6900 u64 64) u128 128),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u124 Z3034 124),(R (R Z7836 u64 64) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z434 65),Z5114,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨(R Z2263 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3496⟩,⟨⟨Z574,Z5223,Z574,Z574⟩,⟨(R Z1552 u126 126),Z5737,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2526 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3852⟩,⟨⟨Z955,(R Z5330 u84 84),Z955,Z955⟩,⟨(R Z1814 u103 103),(R (R Z6763 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2791,Z7699,Z2791,Z2791⟩,Z4586⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5017,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1266 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z6994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z492,(R (R Z5149 u39 39) u103 103),Z492,Z492⟩,⟨Z1419,(R (R Z5626 u39 39) u103 103),Z1419,Z1419⟩,⟨Z2283,(R (R Z7382 u64 64) u128 128),Z2283,Z2283⟩,Z3582⟩,⟨⟨(R Z612 u80 80),Z5243,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),Z5770,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z7524,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4074⟩,⟨⟨Z1003,(R Z5358 u84 84),Z1003,Z1003⟩,⟨Z1831,Z6800,Z1831,Z1831⟩,⟨Z2841,Z7733,Z2841,Z2841⟩,(R (R Z4646 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4927,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1105,Z1105⟩,⟨(R u109 Z1905 109),Z6839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2927 113),Z7770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z286 72),Z5062,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨Z2188,Z7130,Z2188,Z2188⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z519,Z5182,Z519,Z519⟩,⟨(R u29 Z1473 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u47 (R u45 Z2394 45) 47),(R (R Z7435 u16 16) u80 80),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,Z3675⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z5276,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5817 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2665 124),Z7583,(R u124 Z2665 124),(R u124 Z2665 124)⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4958 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,Z5425,Z1146,Z1146⟩,⟨Z1971,(R (R Z6862 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u124 Z2988 124),(R (R Z7807 u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z334 72),(R Z5084 u84 84),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1368,Z5558,Z1368,Z1368⟩,⟨(R Z2241 u111 111),Z7248,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3434⟩,⟨⟨Z557,(R Z5207 u84 84),Z557,Z557⟩,⟨(R u29 Z1505 29),Z5713,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3767⟩,⟨⟨Z926,Z5299,Z926,Z926⟩,⟨Z1761,Z5856,Z1761,Z1761⟩,⟨(R u62 Z2752 62),Z7619,(R u62 Z2752 62),(R u62 Z2752 62)⟩,(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4994 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,Z5464,Z1200,Z1200⟩,⟨Z2070,(R (R Z6936 u16 16) u80 80),Z2070,Z2070⟩,⟨Z3042,(R (R Z7850 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z5120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5594,Z1406,Z1406⟩,⟨(R u124 Z2271 124),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3527⟩,⟨⟨Z581,Z5228,Z581,Z581⟩,⟨(R u29 Z1556 29),Z5746,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3866⟩,⟨⟨Z980,(R Z5335 u84 84),Z980,Z980⟩,⟨Z1819,(R (R Z6780 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2815,Z7707,Z2815,Z2815⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5025,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z7009,Z2152,Z2152⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z498,Z5153,Z498,Z498⟩,⟨Z1427,Z5634,Z1427,Z1427⟩,⟨(R u124 Z2288 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3591⟩,⟨⟨(R Z617 u80 80),Z5249,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1594 93),Z5779,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z7533,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4118⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z5365 u39 39) u84 84) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1835,Z6807,Z1835,Z1835⟩,⟨(R Z2861 u64 64),Z7737,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4907,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1850,Z6813,Z1850,Z1850⟩,⟨(R u88 Z2870 88),(R (R Z7747 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z267,(R (R Z5032 u39 39) u103 103),Z267,Z267⟩,⟨Z1311,Z5499,Z1311,Z1311⟩,⟨Z2166,(R (R Z7033 u64 64) u128 128),Z2166,Z2166⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z503,Z5161,Z503,Z503⟩,⟨Z1442,(R (R Z5655 u39 39) u103 103),Z1442,Z1442⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z7407 u16 16) u80 80),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3616⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5254,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5791 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4169⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4933,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R Z5398 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1937,Z6844,Z1937,Z1937⟩,⟨Z2946,(R (R Z7781 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z291,Z5068,Z291,Z291⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨(R Z2213 u41 41),Z7178,(R Z2213 u41 41),(R Z2213 u41 41)⟩,Z3331⟩,⟨⟨Z542,(R Z5194 u84 84),Z542,Z542⟩,⟨(R u93 Z1485 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2472,(R (R Z7442 u16 16) u80 80),Z2472,Z2472⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5281,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5824 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4965,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1170 u24 24),Z5434,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,Z6869,Z1976,Z1976⟩,⟨(R u124 Z3026 124),Z7818,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z386 72),Z5097,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1383,(R (R Z5565 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2247,(R (R Z7264 u64 64) u128 128),Z2247,Z2247⟩,Z3456⟩,⟨⟨Z563,Z5213,Z563,Z563⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5726 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3800⟩,⟨⟨(R Z932 u84 84),(R Z5314 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,Z6741,Z1789,Z1789⟩,⟨Z2772,(R (R Z7631 u64 64) u128 128),Z2772,Z2772⟩,(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨Z161,Z5006,Z161,Z161⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5469,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u72 Z2075 72),(R (R Z6942 u16 16) u80 80),(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R u124 Z3081 124)⟩,⟨⟨Z472,(R (R Z5130 u39 39) u103 103),Z472,Z472⟩,⟨Z1411,Z5610,Z1411,Z1411⟩,⟨(R u124 Z2276 124),Z7354,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3536⟩,⟨⟨(R Z591 u16 16),Z5235,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5761 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),Z7496,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3876⟩,⟨⟨Z988,(R (R (R Z5344 u39 39) u84 84) u103 103),Z988,Z988⟩,⟨Z1824,(R (R Z6786 u16 16) u80 80),Z1824,Z1824⟩,⟨(R Z2834 u103 103),(R (R Z7717 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4623 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4913 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z5381 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z6829,Z1860,Z1860⟩,⟨Z2878,(R (R Z7753 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z276 72),Z5047,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1322,Z5515,Z1322,Z1322⟩,⟨Z2179,(R (R Z7076 u16 16) u80 80),Z2179,Z2179⟩,Z3211⟩,⟨⟨Z507,(R (R Z5167 u39 39) u103 103),Z507,Z507⟩,⟨Z1451,Z5662,Z1451,Z1451⟩,⟨(R u109 Z2360 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩,⟨⟨Z724,Z5263,Z724,Z724⟩,⟨(R u88 Z1637 88),Z5797,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2616 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4940 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R Z5407 u84 84),Z1128,Z1128⟩,⟨(R Z1950 u46 46),Z6850,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2964 62),(R (R Z7793 u64 64) u128 128),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z300,(R Z5076 u84 84),Z300,Z300⟩,⟨Z1354,Z5545,Z1354,Z1354⟩,⟨Z2224,(R (R Z7195 u16 16) u80 80),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z546,(R Z5198 u84 84),Z546,Z546⟩,⟨(R u93 Z1493 93),Z5689,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z7446 u16 16) u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3730⟩,⟨⟨Z883,(R (R Z5288 u39 39) u103 103),Z883,Z883⟩,⟨Z1750,(R (R Z5834 u39 39) u103 103),Z1750,Z1750⟩,⟨Z2734,Z7606,Z2734,Z2734⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4974,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1175 88),Z5449,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2044,(R (R Z6877 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u124 Z3031 124),(R (R Z7829 u64 64) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5109,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1390,Z5573,Z1390,Z1390⟩,⟨Z2255,Z7284,Z2255,Z2255⟩,Z3489⟩,⟨⟨Z568,Z5217,Z568,Z568⟩,⟨(R u93 Z1531 93),Z5732,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3829⟩,⟨⟨Z941,(R Z5321 u84 84),Z941,Z941⟩,⟨Z1811,Z6755,Z1811,Z1811⟩,⟨(R Z2785 u126 126),Z7694,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5013 u39 39) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1254,Z5475,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6987,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3088 124)⟩,⟨⟨Z488,Z5143,Z488,Z488⟩,⟨Z1415,(R (R Z5617 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u124 Z2280 124),Z7364,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3570⟩,⟨⟨Z600,Z5240,Z600,Z600⟩,⟨(R u93 Z1581 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z7517,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3880⟩,⟨⟨Z997,(R Z5353 u84 84),Z997,Z997⟩,⟨Z1828,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z1828,Z1828⟩,⟨(R Z2838 u103 103),(R (R Z7726 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4632 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4923,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R Z5385 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1868,Z6834,Z1868,Z1868⟩,⟨Z2893,(R (R Z7765 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z283,Z5058,Z283,Z283⟩,⟨Z1329,Z5522,Z1329,Z1329⟩,⟨Z2185,Z7090,Z2185,Z2185⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z511,Z5173,Z511,Z511⟩,⟨(R Z1460 u84 84),Z5667,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u47 (R u45 Z2383 45) 47),(R (R Z7419 u16 16) u80 80),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3639⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5271,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5807,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,Z7580,Z2651,Z2651⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4948 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1135 88),Z5421,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1963,(R (R Z6855 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u124 Z2976 124),Z7799,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z5081 u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1358,Z5553,Z1358,Z1358⟩,⟨(R Z2237 u111 111),Z7210,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3375⟩,⟨⟨Z551,(R Z5202 u84 84),Z551,Z551⟩,⟨(R u29 Z1502 29),Z5704,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩,⟨⟨Z906,Z5294,Z906,Z906⟩,⟨Z1756,Z5846,Z1756,Z1756⟩,⟨(R u62 Z2748 62),Z7614,(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4983 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1184 88),Z5459,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6901,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u124 Z3035 124),(R (R Z7839 u64 64) u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5588,Z1395,Z1395⟩,⟨(R Z2267 u60 60),(R (R Z7300 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3498⟩,⟨⟨Z575,Z5225,Z575,Z575⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3854⟩,⟨⟨Z960,(R Z5331 u84 84),Z960,Z960⟩,⟨Z1815,(R (R Z6764 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2792,Z7700,Z2792,Z2792⟩,(R (R Z4590 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5020,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,Z6996,Z2133,Z2133⟩,(R u124 Z3098 124)⟩,⟨⟨Z495,Z5150,Z495,Z495⟩,⟨Z1421,(R (R Z5627 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u124 Z2284 124),(R (R Z7387 u64 64) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3585⟩,⟨⟨(R Z613 u80 80),Z5246,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1591 93),Z5773,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),Z7526,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4090 u39 39) u103 103)⟩,⟨⟨Z1004,(R Z5359 u84 84),Z1004,Z1004⟩,⟨Z1832,Z6801,Z1832,Z1832⟩,⟨Z2843,Z7734,Z2843,Z2843⟩,(R (R Z4647 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4928,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6840,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2928 113),Z7773,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z287 72),Z5064,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1343,Z5528,Z1343,Z1343⟩,⟨Z2189,(R (R Z7136 u64 64) u128 128),Z2189,Z2189⟩,Z3317⟩,⟨⟨Z522,Z5183,Z522,Z522⟩,⟨(R u29 Z1474 29),Z5675,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z7436 u16 16) u80 80),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5277 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5818 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2668 124),(R (R Z7587 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5426,Z1148,Z1148⟩,⟨Z1972,Z6863,Z1972,Z1972⟩,⟨(R Z2997 u126 126),Z7808,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z352 u103 103),Z5092,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,(R (R Z5559 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2242,Z7249,Z2242,Z2242⟩,Z3451⟩,⟨⟨Z559,Z5208,Z559,Z559⟩,⟨(R u29 Z1506 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3769⟩,⟨⟨Z927,Z5302,Z927,Z927⟩,⟨Z1762,Z5859,Z1762,Z1762⟩,⟨(R u62 Z2754 62),(R (R Z7622 u64 64) u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4997,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1229 88),(R (R Z5465 u39 39) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u72 Z2071 72),(R (R Z6937 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3043⟩,⟨⟨(R Z455 u77 77),Z5121,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1407,(R (R Z5600 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2272,(R (R Z7319 u64 64) u128 128),Z2272,Z2272⟩,Z3528⟩,⟨⟨Z585,Z5229,Z585,Z585⟩,⟨(R u29 Z1557 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩,⟨⟨(R Z983 u84 84),(R Z5336 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1820,(R (R Z6782 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2818,Z7709,Z2818,Z2818⟩,Z4598⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5028,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5488,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z7017,Z2156,Z2156⟩,(R u124 Z3102 124)⟩,⟨⟨Z499,Z5156,Z499,Z499⟩,⟨Z1430,Z5639,Z1430,Z1430⟩,⟨Z2290,(R (R Z7401 u16 16) u80 80),Z2290,Z2290⟩,Z3594⟩,⟨⟨Z671,(R (R Z5250 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1595 93),Z5782,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2602 113),Z7536,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4155⟩,⟨⟨(R Z1011 u24 24),(R Z5367 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1836,Z6809,Z1836,Z1836⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z4670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22805 ok22805)
